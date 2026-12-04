-- Prove2me | Theorems.hex_bc.hex_48.Thm_PositivityTheory_jumpWindows_AdelicCharacterCondition_condAA
-- name    : PositivityTheory.jumpWindows.AdelicCharacterCondition.condAA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:40:30.924484+00:00
-- url     : https://prove2.me/theorems/bc48b50f-328f-5b7e-bfd6-dc7a6cb82e01
-- title:
--   Adelic Character Condition: cond AA
-- statement:
--   The Adelic Character Condition construction uses the cond AA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/AdelicCharacterCondition.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/AdelicCharacterCondition.lean#L23-L30

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_ff.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStandardAdelicAddChar
import Definitions.hex_54.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensVolTop
import Definitions.hex_cf.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensChLift
import Definitions.hex_22.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnifVSpec
import Definitions.hex_86.hex_d9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_AdelicCharacterCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.AdelicCharacterCondition

theorem PositivityTheory.jumpWindows.AdelicCharacterCondition.condAA {E : Type} [Field E] [NumberField E] {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) :
    ∀ᶠ v in (cofinite : Filter (HeightOneSpectrum (𝓞 E))), ∀ t : v.adicCompletion E,
      (∀ s ∈ v.adicCompletionIntegers E, ψ (sFin E (sLoc E v (s * t))) = 1) ↔ t ∈ v.adicCompletionIntegers E := by sorry
