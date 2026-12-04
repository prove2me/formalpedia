-- Prove2me | Theorems.hex_6f.hex_1d.Thm_GlobalTheory_T_ringAction_adjoint_of_adjoint_on_spanning_family
-- name    : GlobalTheory.T.ringAction_adjoint_of_adjoint_on_spanning_family
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:47:46.894985+00:00
-- url     : https://prove2.me/theorems/6f1d4e15-e36f-5504-ad85-e244eb12b7c8
-- title:
--   T: ring Action adjoint of adjoint on spanning family
-- statement:
--   The T construction uses the ring Action adjoint of adjoint on spanning family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingActionAdjointOfAdjointOnSpanningFamilyStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingActionAdjointOfAdjointOnSpanningFamilyStatement.lean#L10-L11

import Mathlib
import Definitions.hex_1f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionAdjointOfAdjointOnSpanningFamily
import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_2b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionAdjointOfAdjointOnSpanningFamilyStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ringAction_adjoint_of_adjoint_on_spanning_family : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (Q : LB (A ⊗ A).left), QHyp A Q → ∀ (O : Type) [Ring O] (bar : O → O) (r : ℕ) (e : Fin r → O), (∀ a b, bar (a + b) = bar a + bar b) → Submodule.span ℤ (Set.range e) = ⊤ → ∀ (act : O → (A ⟶ A)), IsRAct A act → (∀ i, LBIso (Q.pull (lift (fst A A ≫ act (e i)) (snd A A)).left) (Q.pull (lift (fst A A) (snd A A ≫ act (bar (e i)))).left)) → Adj A Q bar act := by sorry
