-- Prove2me | Theorems.hex_cc.hex_61.Thm_GlobalTheory_CompanionTheory_LbcKillN_conj_mul_pow
-- name    : GlobalTheory.CompanionTheory.LbcKillN.conj_mul_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:03:35.400849+00:00
-- url     : https://prove2.me/theorems/cc6186b0-74d2-56a5-81f4-79373a8ab1dc
-- title:
--   Lbc Kill N: conj mul pow
-- statement:
--   The Lbc Kill N construction uses the conj mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L214-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean#L214-L221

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

theorem GlobalTheory.CompanionTheory.LbcKillN.conj_mul_pow (θ : MulAut G) (t : G) (i : ℕ) :
    (MulAut.conj t * θ) ^ i = MulAut.conj (PositivityTheory.Lbc.tnorm θ i t) * θ ^ i := by sorry
