-- Prove2me | Theorems.hex_8e.hex_e7.Thm_WeilConjectures_Etale_rsl_stage_facts
-- name    : WeilConjectures.Etale.rsl_stage_facts
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T18:41:06.624025+00:00
-- url     : https://prove2.me/theorems/8ee7edb5-79a2-5fed-a177-9f1a418d1bcc
-- title:
--   The ring system of the étale neighbourhoods of a geometric point
-- statement:
--   For a geometric point $s:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ ($\Omega$ separably closed), $\mathcal O^{sh}$ is the strict henselization of $B$ at $s$. For a geometric point $s$ of $\operatorname{Spec}B$, $(B_i)_{i\in I_0}$ denotes the rings of a cofinal system of affine étale neighbourhoods of $s$, with $\varphi_i:B\to B_i$ and $\psi_i:B_i\to\mathcal O^{sh}$. Then: the transition maps $B_i\to B_k$ (for $k\to i$) are compatible with the $\varphi_i$; $\psi_i\circ\varphi_i$ is the canonical map $B\to\mathcal O^{sh}$ for every $i$; and the transition maps $\operatorname{Spec}B_k\to\operatorname{Spec}B_i$ are étale.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS), the strict henselization as a colimit over étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry WeilConjectures.Etale WeilConjectures.Etale.ShStalk

theorem WeilConjectures.Etale.rsl_stage_facts {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) :
    (∀ {i j : I₀ s} (a : i ⟶ j), ((RSL.Rf s).map a.op).hom.comp (RSL.phi s j) = RSL.phi s i) ∧
    (∀ i : I₀ s, ((RSL.coc s).ι.app (Opposite.op i)).hom.comp (RSL.phi s i) =
      algebraMap B (OSh s)) ∧
    (∀ {i k : I₀ s} (g : k ⟶ i),
      AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom ((RSL.Rf s).map g.op).hom))) := by sorry
