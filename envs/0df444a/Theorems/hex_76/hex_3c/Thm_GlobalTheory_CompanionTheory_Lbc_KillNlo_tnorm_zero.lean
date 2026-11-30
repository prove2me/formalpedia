-- Prove2me | Theorems.hex_76.hex_3c.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_tnorm_zero
-- name    : GlobalTheory.CompanionTheory.Lbc.KillNlo.tnorm_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:04:48.070237+00:00
-- url     : https://prove2.me/theorems/763c8d83-a7f1-5e55-bdb1-655b5b56b2a8
-- title:
--   Kill Nlo: tnorm zero
-- statement:
--   The Kill Nlo construction uses the tnorm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L23-L24

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_59.hex_ba.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraExtra
import Definitions.hex_d5.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousInvOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel Filter Topology PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc GlobalTheory.CompanionTheory.Lbc.KillNlo
variable {G : Type} [Group G]

theorem GlobalTheory.CompanionTheory.Lbc.KillNlo.tnorm_zero (θ : MulAut G) (x : G) : tnorm θ 0 x = 1 := by sorry
