-- Prove2me | Theorems.hex_53.hex_df.Thm_WeilConjectures_TraceFormula_Model_Cx_liftInv_step
-- name    : WeilConjectures.TraceFormula.Model.Cx.liftInv_step
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:51:55.541807+00:00
-- url     : https://prove2.me/theorems/53dfcc67-1ca9-5eb1-bd04-76023b8b3022
-- title:
--   Inductive step of the lift through a quasi-isomorphism, descending in degree
-- statement:
--   For a quasi-isomorphism $u:D\to L$, a chain map $w:P\to L$ from a complex of projectives and a partial lift with partial homotopy valid from degree $k+1$ on (`LiftInv u w (k+1)`), there is one valid from degree $k$ on. Here `Cx R` is the concrete model of chain complexes of $R$-modules indexed by $\mathbb N$ used for trace formulas, `IsChain` says a family of linear maps is a chain map, `IsQIso` that it is a quasi-isomorphism and `Htp` that two chain maps are homotopic.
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

theorem WeilConjectures.TraceFormula.Model.Cx.liftInv_step (hu : IsChain D L u) (hq : IsQIso D L u) {w : ∀ i, P.X i →ₗ[R] L.X i}
    (hw : IsChain P L w) (k : ℕ) {w' : ∀ i, P.X i →ₗ[R] D.X i}
    {s : ∀ i, P.X (i + 1) →ₗ[R] L.X i} (hI : LiftInv u w (k + 1) w' s) :
    ∃ w'' s', LiftInv u w k w'' s' := by sorry
