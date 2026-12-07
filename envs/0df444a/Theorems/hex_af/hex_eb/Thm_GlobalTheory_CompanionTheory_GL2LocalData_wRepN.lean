-- Prove2me | Theorems.hex_af.hex_eb.Thm_GlobalTheory_CompanionTheory_GL2LocalData_wRepN
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.wRepN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:24:19.335379+00:00
-- url     : https://prove2.me/theorems/afebd6f5-2892-542a-a68e-fed38e175819
-- title:
--   GL2 Local Data: w Rep N
-- statement:
--   The GL2 Local Data construction uses the w Rep N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RWMulN.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RWMulN.lean#L55-L57

import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWMulN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section

theorem GlobalTheory.CompanionTheory.GL2LocalData.wRepN : Ad3.K.GL2LocalData.WRepN := by sorry
