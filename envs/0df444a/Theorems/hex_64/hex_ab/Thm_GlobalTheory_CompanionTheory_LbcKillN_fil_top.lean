-- Prove2me | Theorems.hex_64.hex_ab.Thm_GlobalTheory_CompanionTheory_LbcKillN_fil_top
-- name    : GlobalTheory.CompanionTheory.LbcKillN.fil_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:03:36.692159+00:00
-- url     : https://prove2.me/theorems/64ab5750-f885-5c71-a989-e7897cef9616
-- title:
--   Lbc Kill N: fil top
-- statement:
--   The Lbc Kill N construction uses the fil top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L48-L50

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
variable {J Jm Jt Jp Nl T Nu : Subgroup G} {ψ : MulAut G}

theorem GlobalTheory.CompanionTheory.LbcKillN.fil_top (hmJ : Jm ≤ J) (htJ : Jt ≤ J) (hpJ : Jp ≤ J)
    (hfact : ∀ x ∈ J, ∃ a ∈ Jm, ∃ b ∈ Jt, ∃ c ∈ Jp, x = a * b * c) : Fil Jm Jt Jp Jp := by sorry
