-- Prove2me | Theorems.hex_98.hex_38.Thm_WeilConjectures_TraceFormula_Model_Cx_htp_of_htp_comp
-- name    : WeilConjectures.TraceFormula.Model.Cx.htp_of_htp_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:47.071159+00:00
-- url     : https://prove2.me/theorems/98387a1a-7765-5f33-be44-5e48a01509e1
-- title:
--   Lifts through a quasi-isomorphism from a bounded complex of projectives are unique up to homotopy
-- statement:
--   Let $P$ be a complex of projective $R$-modules vanishing above degree $N$, $u:D\to L$ a quasi-isomorphism and $a,b:P\to D$ chain maps. If $u\circ a$ and $u\circ b$ are homotopic, so are $a$ and $b$. Here `Cx R` is the concrete model of chain complexes of $R$-modules indexed by $\mathbb N$ used for trace formulas, `IsChain` says a family of linear maps is a chain map, `IsQIso` that it is a quasi-isomorphism and `Htp` that two chain maps are homotopic.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Model
open Cx
universe u v v' v''
variable {R : Type u} [CommRing R] {P : Cx.{u, v} R} {D : Cx.{u, v'} R} {L : Cx.{u, v''} R}
  {u : ∀ i, D.X i →ₗ[R] L.X i}
variable [∀ i, Module.Projective R (P.X i)] {N : ℕ}

theorem WeilConjectures.TraceFormula.Model.Cx.htp_of_htp_comp (hP : ∀ i, N < i → Subsingleton (P.X i)) (hu : IsChain D L u)
    (hq : IsQIso D L u) {a b : ∀ i, P.X i →ₗ[R] D.X i} (ha : IsChain P D a) (hb : IsChain P D b)
    (h : Htp P L (fun i ↦ (u i).comp (a i)) fun i ↦ (u i).comp (b i)) : Htp P D a b := by sorry
