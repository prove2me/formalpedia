-- Prove2me | Theorems.hex_a4.hex_39.Thm_GlobalTheory_CompanionTheory_LbcKillN_inv_mem_of_map
-- name    : GlobalTheory.CompanionTheory.LbcKillN.inv_mem_of_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:03:37.997198+00:00
-- url     : https://prove2.me/theorems/a4399c5b-bc34-563d-b5b7-353fd24cc9fb
-- title:
--   Lbc Kill N: inv mem of map
-- statement:
--   The Lbc Kill N construction uses the inv mem of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L228-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L228-L232

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbcKillN
variable {G : Type} [Group G]

theorem GlobalTheory.CompanionTheory.LbcKillN.inv_mem_of_map {H : Subgroup G} {θ : MulAut G} (h : H.map θ.toMonoidHom = H) {x : G} (hx : x ∈ H) :
    θ⁻¹ x ∈ H := by sorry
