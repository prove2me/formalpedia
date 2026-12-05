-- Prove2me | Theorems.hex_c1.hex_60.Thm_GlobalTheory_T_exists_polyDiffOp_radialPart_eq_shiftedOperator
-- name    : GlobalTheory.T.exists_polyDiffOp_radialPart_eq_shiftedOperator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:31:33.510291+00:00
-- url     : https://prove2.me/theorems/c1606c54-f13d-597f-b2a4-43172a2b19ef
-- title:
--   T: exists poly Diff Op radial Part eq shifted Operator
-- statement:
--   The T construction uses the exists poly Diff Op radial Part eq shifted Operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPolyDiffOpRadialPartEqShiftedOperatorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPolyDiffOpRadialPartEqShiftedOperatorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPolyDiffOpRadialPartEqShiftedOperator
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_8f.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPolyDiffOpRadialPartEqShiftedOperatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_polyDiffOp_radialPart_eq_shiftedOperator : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (d.L.Ahat y) := by sorry
