-- Prove2me | Theorems.hex_ce.hex_b6.Thm_GlobalTheory_CompanionTheory_JCModulus_nabs_lt_one_of_valuation_lt_one
-- name    : GlobalTheory.CompanionTheory.JCModulus.nabs_lt_one_of_valuation_lt_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:32:17.821126+00:00
-- url     : https://prove2.me/theorems/ceb65278-9b8b-5510-9495-47ac951d0d12
-- title:
--   JCModulus: nabs lt one of valuation lt one
-- statement:
--   The JCModulus construction uses the nabs lt one of valuation lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusContractingBlockLtOne.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusContractingBlockLtOne.lean#L56-L63

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_e9.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusContractingBlockLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JCModulus

theorem GlobalTheory.CompanionTheory.JCModulus.nabs_lt_one_of_valuation_lt_one (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (t : kˣ) (ht : ValuativeRel.valuation k (t : k) < 1) :
    nabs k t < 1 := by sorry
