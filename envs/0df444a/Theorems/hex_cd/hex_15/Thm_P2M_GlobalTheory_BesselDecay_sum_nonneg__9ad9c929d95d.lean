-- Prove2me | Theorems.hex_cd.hex_15.Thm_P2M_GlobalTheory_BesselDecay_sum_nonneg__9ad9c929d95d
-- name    : P2M_GlobalTheory_BesselDecay_sum_nonneg__9ad9c929d95d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:20.474777+00:00
-- url     : https://prove2.me/theorems/cd1585d0-34e5-5f20-9b08-78b42a3c5cc4
-- title:
--   P2 M Global Theory Bessel Decay sum nonneg  9ad9c929d95d: P2 M Global Theory Bessel Decay sum nonneg  9ad9c929d95d
-- statement:
--   The P2 M Global Theory Bessel Decay sum nonneg  9ad9c929d95d construction uses the P2 M Global Theory Bessel Decay sum nonneg  9ad9c929d95d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumNonneg.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumNonneg.lean#L18-L22

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_d3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumNonneg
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
open GlobalTheory GlobalTheory.BesselDecay

theorem P2M_GlobalTheory_BesselDecay_sum_nonneg__9ad9c929d95d {α : Type} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (L : List α) : 0 ≤ (L.map f).sum := by sorry

alias «GlobalTheory».«BesselDecay».«sum_nonneg'» := P2M_GlobalTheory_BesselDecay_sum_nonneg__9ad9c929d95d
