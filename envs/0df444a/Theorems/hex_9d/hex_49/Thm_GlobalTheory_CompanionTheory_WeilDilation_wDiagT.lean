-- Prove2me | Theorems.hex_9d.hex_49.Thm_GlobalTheory_CompanionTheory_WeilDilation_wDiagT
-- name    : GlobalTheory.CompanionTheory.WeilDilation.wDiagT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:23.362818+00:00
-- url     : https://prove2.me/theorems/9d4989a3-307d-581d-9029-debc1abfc4c2
-- title:
--   Weil Dilation: w Diag T
-- statement:
--   The Weil Dilation construction uses the w Diag T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NsgDivNorm.lean#L36-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NsgDivNorm.lean#L36-L102

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_5b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NsgDivNorm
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilDilation

theorem GlobalTheory.CompanionTheory.WeilDilation.wDiagT : Ad3.K.GL2LocalData.WDiagT := by sorry
