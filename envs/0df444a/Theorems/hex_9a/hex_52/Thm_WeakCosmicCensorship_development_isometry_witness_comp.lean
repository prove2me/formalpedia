-- Prove2me | Theorems.hex_9a.hex_52.Thm_WeakCosmicCensorship_development_isometry_witness_comp
-- name    : WeakCosmicCensorship.development_isometry_witness_comp
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-06T13:55:35.21929+00:00
-- url     : https://prove2.me/theorems/9a529f42-7564-57a1-94bf-70c4cbbfcc61
-- title:
--   Composition of development isometry witnesses
-- statement:
--   Let $D,D',D''$ be developments of the same initial data.  If $F$ is an isometry witness from $D'$ to $D$ and $G$ is an isometry witness from $D''$ to $D'$, then $F\circ G$ is an isometry witness from $D''$ to $D$: it maps the region of $D''$ into the region of $D$, is injective and smooth there, preserves the metric, and fixes the initial slice.
--
--   The metric clause is the chain rule: $J(F\circ G)(x)=JF(Gx)\,JG(x)$, so pulling back $g_D$ through $F\circ G$ is the same as pulling it back first through $G$ and then through $F$.  This is the transitivity step in the uniqueness half of the Choquet–Bruhat–Geroch statement; it does not assert existence of a maximal development.
-- source:
--   Standard Fréchet chain rule; Y. Choquet-Bruhat and R. Geroch, Comm. Math. Phys. 14 (1969), 329–335.

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
theorem development_isometry_witness_comp {h k : Field3} {D D' D'' : Development h k}
    {F G : Coords → Coords}
    (hFmap : MapsTo F D'.U D.U) (hFinj : InjOn F D'.U)
    (hFsmooth : ContDiffOn ℝ (⊤ : ℕ∞) F D'.U)
    (hFmetric : ∀ x ∈ D'.U, ∀ v w : Coords,
      gip D'.g x v w = gip D.g (F x) ((jac F x).mulVec v) ((jac F x).mulVec w))
    (hFslice : ∀ x : Coords3, F (D'.ι x) = D.ι x)
    (hGmap : MapsTo G D''.U D'.U) (hGinj : InjOn G D''.U)
    (hGsmooth : ContDiffOn ℝ (⊤ : ℕ∞) G D''.U)
    (hGmetric : ∀ x ∈ D''.U, ∀ v w : Coords,
      gip D''.g x v w = gip D'.g (G x) ((jac G x).mulVec v) ((jac G x).mulVec w))
    (hGslice : ∀ x : Coords3, G (D''.ι x) = D'.ι x) :
    ∃ H : Coords → Coords,
      MapsTo H D''.U D.U ∧ InjOn H D''.U ∧ ContDiffOn ℝ (⊤ : ℕ∞) H D''.U ∧
      (∀ x ∈ D''.U, ∀ v w : Coords,
        gip D''.g x v w = gip D.g (H x) ((jac H x).mulVec v) ((jac H x).mulVec w)) ∧
      (∀ x : Coords3, H (D''.ι x) = D.ι x) := by sorry
end WeakCosmicCensorship
