-- Prove2me | Theorems.hex_cb.hex_3f.Thm_GlobalTheory_BpDiscreteSeriesTwoInputs_thmBpAt_mono
-- name    : GlobalTheory.BpDiscreteSeriesTwoInputs.thmBpAt_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:11:32.168423+00:00
-- url     : https://prove2.me/theorems/cb3f0d64-6263-54cd-a65b-a3f27f317d74
-- title:
--   Bp Discrete Series Two Inputs: thm Bp At mono
-- statement:
--   The Bp Discrete Series Two Inputs construction uses the thm Bp At mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PointwiseBoundDiscreteSeriesCoefficients.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PointwiseBoundDiscreteSeriesCoefficients.lean#L20-L26

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_3f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesKFiniteCoeffCapelliEigenDecayStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundCapelliEigenfunctionStatement
import Definitions.hex_1a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefficientExpansionBoundBallStatement
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HcParamSubIntegral
import Definitions.hex_ca.hex_08.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InterlaceHalf
import Definitions.hex_89.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MarginArithClosing
import Definitions.hex_e7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumOfStdHyp
import Definitions.hex_20.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliParamMemIntAddHalf
import Definitions.hex_a8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundDiscreteSeriesCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt
open GlobalTheory GlobalTheory.BpDiscreteSeriesTwoInputs

theorem GlobalTheory.BpDiscreteSeriesTwoInputs.thmBpAt_mono {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    {p : KB.Pl P Wp Wq} {f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} {b C C' : ℝ} {n₀ p₀ : ℕ}
    (hb : 1 ≤ b) (hC : C ≤ C') (h : TBB.ThmBpAt p f b C n₀ p₀) : TBB.ThmBpAt p f b C' n₀ p₀ := by sorry
