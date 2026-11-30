-- Prove2me | Theorems.hex_a4.hex_d8.Thm_GlobalTheory_CompanionTheory_Lbc_KillNlo_inv_apply_mem
-- name    : GlobalTheory.CompanionTheory.Lbc.KillNlo.inv_apply_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:05:48.457026+00:00
-- url     : https://prove2.me/theorems/a4d8d127-9a07-5b8a-8e08-0c402c8c1101
-- title:
--   Kill Nlo: inv apply mem
-- statement:
--   The Kill Nlo construction uses the inv apply mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousInvOfPowEqOne.lean#L40-L44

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

theorem GlobalTheory.CompanionTheory.Lbc.KillNlo.inv_apply_mem {H : Subgroup G} {θ : MulAut G} (h : H.map θ.toMonoidHom = H) {x : G}
    (hx : x ∈ H) : θ⁻¹ x ∈ H := by sorry
