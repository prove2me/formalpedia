-- Prove2me | Theorems.hex_a5.hex_c8.Thm_WeilConjectures_TraceFormula_Model_Cx_uniqInv_step
-- name    : WeilConjectures.TraceFormula.Model.Cx.uniqInv_step
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:51:55.462587+00:00
-- url     : https://prove2.me/theorems/a5c8af02-945a-50a2-b505-85653b3d63d5
-- title:
--   Inductive step of the uniqueness of lifts up to homotopy, descending in degree
-- statement:
--   For a quasi-isomorphism $u:D\to L$, a chain map $c:P\to D$ from a complex of projectives with $u\circ c$ null-homotopic through $t$, and a partial null-homotopy of $c$ valid from degree $k+1$ on (`UniqInv u c t (k+1)`), there is one valid from degree $k$ on. Here `Cx R` is the concrete model of chain complexes of $R$-modules indexed by $\mathbb N$ used for trace formulas, `IsChain` says a family of linear maps is a chain map, `IsQIso` that it is a quasi-isomorphism and `Htp` that two chain maps are homotopic.
-- source:
--   Auxiliary lemma of this formalization (homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_1a.Def_WeilConjectures_TraceFormula_CorollaryModelLift
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Model
open Cx
universe u v v' v''
variable {R : Type u} [CommRing R] {P : Cx.{u, v} R} {D : Cx.{u, v'} R} {L : Cx.{u, v''} R}
  {u : ∀ i, D.X i →ₗ[R] L.X i}
variable [∀ i, Module.Projective R (P.X i)] {N : ℕ}

theorem WeilConjectures.TraceFormula.Model.Cx.uniqInv_step (hu : IsChain D L u) (hq : IsQIso D L u) {c : ∀ i, P.X i →ₗ[R] D.X i}
    (hcc : IsChain P D c) {t : ∀ i, P.X (i + 1) →ₗ[R] L.X i}
    (ht : ∀ i x, u i (c i x) = hc P L t i x) (k : ℕ) {s : ∀ i, P.X (i + 1) →ₗ[R] D.X i}
    {r : ∀ i, P.X (i + 2) →ₗ[R] L.X i} (hI : UniqInv u c t (k + 1) s r) :
    ∃ s' r', UniqInv u c t k s' r' := by sorry
