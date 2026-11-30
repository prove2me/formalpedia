-- Prove2me | Theorems.hex_a5.hex_4e.Thm_GlobalTheory_BesselOrth_inner_toLp
-- name    : GlobalTheory.BesselOrth.inner_toLp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:03:50.080415+00:00
-- url     : https://prove2.me/theorems/a54e4fbe-ed83-5b1b-97de-7179e941cff2
-- title:
--   Bessel Orth: inner to Lp
-- statement:
--   The Bessel Orth construction uses the inner to Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsometricBesselCompare.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsometricBesselCompare.lean#L22-L27

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_e9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselSideBoundStatement
import Definitions.hex_41.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureIntegralRmulBesselGroupStatement
import Definitions.hex_f9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAtStatement
import Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesParameterUnique
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_c7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometricBesselCompare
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
noncomputable section
open GlobalTheory GlobalTheory.BesselOrth
variable {X E : Type} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem GlobalTheory.BesselOrth.inner_toLp {f g : X → E} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ ∂ν := by sorry
