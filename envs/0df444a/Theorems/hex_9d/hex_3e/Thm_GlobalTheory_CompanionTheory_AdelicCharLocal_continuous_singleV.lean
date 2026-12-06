-- Prove2me | Theorems.hex_9d.hex_3e.Thm_GlobalTheory_CompanionTheory_AdelicCharLocal_continuous_singleV
-- name    : GlobalTheory.CompanionTheory.AdelicCharLocal.continuous_singleV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T21:07:52.686912+00:00
-- url     : https://prove2.me/theorems/9d3eabf2-c311-5d38-8e15-bc169b814e19
-- title:
--   Adelic Char Local: continuous single V
-- statement:
--   The Adelic Char Local construction uses the continuous single V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasicCharacterLocalComponent.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BasicCharacterLocalComponent.lean#L10-L20

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_fe.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicCharacterLocalComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicCharLocal
open NumberField IsDedekindDomain

theorem GlobalTheory.CompanionTheory.AdelicCharLocal.continuous_singleV (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (HeckeCharacterZeroLocus.SiegelWeilU.singleV F v) := by sorry
