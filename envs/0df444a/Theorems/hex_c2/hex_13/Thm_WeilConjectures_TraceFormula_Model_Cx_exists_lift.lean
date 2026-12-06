-- Prove2me | Theorems.hex_c2.hex_13.Thm_WeilConjectures_TraceFormula_Model_Cx_exists_lift
-- name    : WeilConjectures.TraceFormula.Model.Cx.exists_lift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:48:00.54335+00:00
-- url     : https://prove2.me/theorems/c21347b0-ec4d-55ff-969a-9becfa3114f5
-- title:
--   Chain maps from a bounded complex of projectives lift through a quasi-isomorphism up to homotopy
-- statement:
--   Let $P$ be a complex of projective $R$-modules vanishing above degree $N$, $u:D\to L$ a quasi-isomorphism and $w:P\to L$ a chain map. There is a chain map $w':P\to D$ with $u\circ w'$ homotopic to $w$. Here `Cx R` is the concrete model of chain complexes of $R$-modules indexed by $\mathbb N$ used for trace formulas, `IsChain` says a family of linear maps is a chain map, `IsQIso` that it is a quasi-isomorphism and `Htp` that two chain maps are homotopic.
-- source:
--   Standard (lifting through quasi-isomorphisms from bounded complexes of projectives). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Model
open Cx
universe u v v' v''
variable {R : Type u} [CommRing R] {P : Cx.{u, v} R} {D : Cx.{u, v'} R} {L : Cx.{u, v''} R}
  {u : ∀ i, D.X i →ₗ[R] L.X i}
variable [∀ i, Module.Projective R (P.X i)] {N : ℕ}

theorem WeilConjectures.TraceFormula.Model.Cx.exists_lift (hP : ∀ i, N < i → Subsingleton (P.X i)) (hu : IsChain D L u)
    (hq : IsQIso D L u) {w : ∀ i, P.X i →ₗ[R] L.X i} (hw : IsChain P L w) :
    ∃ w' : ∀ i, P.X i →ₗ[R] D.X i, IsChain P D w' ∧ Htp P L (fun i ↦ (u i).comp (w' i)) w := by sorry
