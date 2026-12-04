-- Prove2me | Theorems.hex_d1.hex_10.Thm_GlobalTheory_AdeleCharConductor_finprod_absNorm_zpow_count
-- name    : GlobalTheory.AdeleCharConductor.finprod_absNorm_zpow_count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:16:28.956687+00:00
-- url     : https://prove2.me/theorems/d110ab7b-24bb-5a68-9aef-b3724945faae
-- title:
--   Adele Char Conductor: finprod abs Norm zpow count
-- statement:
--   The Adele Char Conductor construction uses the finprod abs Norm zpow count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicCharacterFrequenciesAndConductorProduct.lean#L229-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicCharacterFrequenciesAndConductorProduct.lean#L229-L240

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdeleCharConductor
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.AdeleCharConductor.finprod_absNorm_zpow_count {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) :
    ∏ᶠ u : HeightOneSpectrum (𝓞 F), (Ideal.absNorm u.asIdeal : ℝ) ^ FractionalIdeal.count F u I =
      ((FractionalIdeal.absNorm I : ℚ) : ℝ) := by sorry
