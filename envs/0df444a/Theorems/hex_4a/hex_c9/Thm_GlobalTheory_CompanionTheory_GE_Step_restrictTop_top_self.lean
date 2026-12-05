-- Prove2me | Theorems.hex_4a.hex_c9.Thm_GlobalTheory_CompanionTheory_GE_Step_restrictTop_top_self
-- name    : GlobalTheory.CompanionTheory.GE.Step.restrictTop_top_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:58:29.183135+00:00
-- url     : https://prove2.me/theorems/4ac99c76-6608-5b67-ad05-eb6abff870ee
-- title:
--   Step: restrict Top top self
-- statement:
--   The Step construction uses the restrict Top top self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedGradedGenerationGlobalSections.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedGradedGenerationGlobalSections.lean#L12-L15

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_32.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedGradedGenerationGlobalSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step

theorem GlobalTheory.CompanionTheory.GE.Step.restrictTop_top_self {X : Scheme.{0}} (r : Γ(X, ⊤)) : restrictTop (⊤ : X.Opens) r = r := by sorry
