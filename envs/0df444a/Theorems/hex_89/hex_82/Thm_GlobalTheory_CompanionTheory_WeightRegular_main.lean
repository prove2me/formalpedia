-- Prove2me | Theorems.hex_89.hex_82.Thm_GlobalTheory_CompanionTheory_WeightRegular_main
-- name    : GlobalTheory.CompanionTheory.WeightRegular.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:49.656413+00:00
-- url     : https://prove2.me/theorems/89824a38-ebde-51f0-8d73-1b0584f48b03
-- title:
--   Weight Regular: main
-- statement:
--   The Weight Regular construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightRegularity.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightRegularity.lean#L76-L77

import Mathlib
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_93.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightRegularity
import Theorems.hex_88.hex_10.Thm_GlobalTheory_CompanionTheory_WeightClosed_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeightRegular

theorem GlobalTheory.CompanionTheory.WeightRegular.main : Ad3.LR.DTr.WeightVanishesNegDetSmoothPosDet := by sorry
