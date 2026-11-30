-- Prove2me | Theorems.hex_9c.hex_56.Thm_GlobalTheory_CompanionTheory_LbcKillN_twist_inv_apply
-- name    : GlobalTheory.CompanionTheory.LbcKillN.twist_inv_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:31.775137+00:00
-- url     : https://prove2.me/theorems/9c566ce5-852b-5a4a-8724-3e6996649b19
-- title:
--   Lbc Kill N: twist inv apply
-- statement:
--   The Lbc Kill N construction uses the twist inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L234-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L234-L236

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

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

theorem GlobalTheory.CompanionTheory.LbcKillN.twist_inv_apply (θ : MulAut G) (t x : G) :
    (θ * MulAut.conj t)⁻¹ x = t⁻¹ * θ⁻¹ x * t := by sorry
