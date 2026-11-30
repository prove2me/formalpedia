-- Prove2me | Theorems.hex_4d.hex_d9.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_iterate_twist_mul
-- name    : GlobalTheory.CompanionTheory.Lbc.KillNlo.iterate_twist_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:34:57.281326+00:00
-- url     : https://prove2.me/theorems/4dd95a7e-a4cb-589b-8b94-f40a0f480cac
-- title:
--   Kill Nlo: iterate twist mul
-- statement:
--   The Kill Nlo construction uses the iterate twist mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L83-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L83-L95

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

theorem GlobalTheory.CompanionTheory.Lbc.KillNlo.iterate_twist_mul (θ : MulAut G) {l : ℕ} (hθ : θ ^ l = 1) (u : G) (m : ℕ) (x : G) :
    (fun y => θ⁻¹ (u⁻¹ * y * u))^[l * m] x =
      (tnorm θ l u ^ m)⁻¹ * x * tnorm θ l u ^ m := by sorry
