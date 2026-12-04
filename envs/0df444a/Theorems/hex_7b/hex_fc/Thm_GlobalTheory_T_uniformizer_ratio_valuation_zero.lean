-- Prove2me | Theorems.hex_7b.hex_fc.Thm_GlobalTheory_T_uniformizer_ratio_valuation_zero
-- name    : GlobalTheory.T.uniformizer_ratio_valuation_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:52:04.148303+00:00
-- url     : https://prove2.me/theorems/7bfc1dea-dcd9-5078-a023-6ad2a8eef9f4
-- title:
--   T: uniformizer ratio valuation zero
-- statement:
--   The T construction uses the uniformizer ratio valuation zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerRatioValuationZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerRatioValuationZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_17.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerRatioValuationZero
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_1e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerRatioValuationZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.uniformizer_ratio_valuation_zero : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (ϖ ϖ' : 𝓞 F), ϖ ∈ v.asIdeal → ϖ ∉ v.asIdeal ^ 2 → ϖ' ∈ v.asIdeal → ϖ' ∉ v.asIdeal ^ 2 → ∀ U : (v.adicCompletion F)ˣ, (U : v.adicCompletion F) * algebraMap F (v.adicCompletion F) (ϖ : F) = algebraMap F (v.adicCompletion F) (ϖ' : F) → GroundTheory.LocalField.ord (U : v.adicCompletion F) = 0 := by sorry
