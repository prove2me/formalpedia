-- Prove2me | Theorems.hex_86.hex_3a.Thm_GlobalTheory_CompanionTheory_WeilChoice_wchoice
-- name    : GlobalTheory.CompanionTheory.WeilChoice.wchoice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:30.898546+00:00
-- url     : https://prove2.me/theorems/863a2ff0-35eb-5b86-8acf-cfa2e29931a9
-- title:
--   Weil Choice: wchoice
-- statement:
--   The Weil Choice construction uses the wchoice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RWConstMul.lean#L36-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RWConstMul.lean#L36-L59

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilChoice

theorem GlobalTheory.CompanionTheory.WeilChoice.wchoice : Ad3.K.GL2LocalData.WChoice := by sorry
