-- Prove2me | Theorems.hex_d0.hex_ef.Thm_GlobalTheory_T_polyLift_conjLastMinor_mul_radialPairTerm
-- name    : GlobalTheory.T.polyLift_conjLastMinor_mul_radialPairTerm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:43:32.214241+00:00
-- url     : https://prove2.me/theorems/d0ef51a8-1ed6-547e-b0bb-cdb1e02e4838
-- title:
--   T: poly Lift conj Last Minor mul radial Pair Term
-- statement:
--   The T construction uses the poly Lift conj Last Minor mul radial Pair Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolyLiftConjLastMinorMulRadialPairTermStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PolyLiftConjLastMinorMulRadialPairTermStatement.lean#L6-L7

import Mathlib
import Definitions.hex_01.hex_98.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyLiftConjLastMinorMulRadialPairTerm
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_02.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyLiftConjLastMinorMulRadialPairTermStatement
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

theorem GlobalTheory.T.polyLift_conjLastMinor_mul_radialPairTerm : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (rh d y) := by sorry
