-- Prove2me | Theorems.hex_66.hex_62.Thm_PositivityTheory_SiegelWeilFormula_ThetaDictR_PureA_ev_int_adele
-- name    : PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA.ev_int_adele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:45:24.65137+00:00
-- url     : https://prove2.me/theorems/66623f3d-6139-5182-b205-e8825e0b560b
-- title:
--   Pure A: ev int adele
-- statement:
--   The Pure A construction uses the ev int adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/BasisReprMap.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/BasisReprMap.lean#L45-L48

import Definitions.hex_92.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_RelReal
import Definitions.hex_93.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_BasisReprMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.ThetaDictR PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.ThetaDictR.PureA.ev_int_adele (a : HeckeCharacterZeroLocus.SiegelWeilU.AF F) :
    ∀ᶠ v in cofinite, phiV v a ∈ (v : HeightOneSpectrum (𝓞 F)).adicCompletionIntegers F := by sorry
