-- Prove2me | Theorems.hex_c2.hex_f7.Thm_GlobalTheory_CompanionTheory_WeilCentral_wCen
-- name    : GlobalTheory.CompanionTheory.WeilCentral.wCen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:32.668892+00:00
-- url     : https://prove2.me/theorems/c2f78e1d-0a73-567e-b64c-358aac74eb38
-- title:
--   Weil Central: w Cen
-- statement:
--   The Weil Central construction uses the w Cen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilCentralCharacterHypothesis.lean#L22-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilCentralCharacterHypothesis.lean#L22-L152

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Definitions.hex_04.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCompUnitMul
import Definitions.hex_2f.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCentralCharacterHypothesis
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilCentral

theorem GlobalTheory.CompanionTheory.WeilCentral.wCen : Ad3.K.GL2LocalData.WCen := by sorry
