-- Prove2me | Theorems.hex_ad.hex_6a.Thm_GlobalTheory_T_aemeasurable_besselNormIntegrand_bigCell
-- name    : GlobalTheory.T.aemeasurable_besselNormIntegrand_bigCell
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:54:01.09667+00:00
-- url     : https://prove2.me/theorems/ad6a37f6-ff10-56cf-8383-2befce0d9c21
-- title:
--   T: aemeasurable bessel Norm Integrand big Cell
-- statement:
--   The T construction uses the aemeasurable bessel Norm Integrand big Cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AemeasurableBesselNormIntegrandBigCellStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AemeasurableBesselNormIntegrandBigCellStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AemeasurableBesselNormIntegrandBigCell
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_41.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AemeasurableBesselNormIntegrandBigCellStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.aemeasurable_besselNormIntegrand_bigCell : ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), ContinuousOn F (B.GV P.k P.r) → AEMeasurable fun c : Fin (P.r + 1) → ℂ => ENNReal.ofReal (TBB.Ew p (fun _ => 1) F (P.r + 1) [] (TBB.bigPt P.r c)) := by sorry
