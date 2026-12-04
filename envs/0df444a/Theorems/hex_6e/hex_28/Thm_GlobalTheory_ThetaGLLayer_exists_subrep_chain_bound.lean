-- Prove2me | Theorems.hex_6e.hex_28.Thm_GlobalTheory_ThetaGLLayer_exists_subrep_chain_bound
-- name    : GlobalTheory.ThetaGLLayer.exists_subrep_chain_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:26:42.203224+00:00
-- url     : https://prove2.me/theorems/6e28f197-bf03-5a9a-96ec-27875d059bff
-- title:
--   Theta GLLayer: exists subrep chain bound
-- statement:
--   The Theta GLLayer construction uses the exists subrep chain bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaRankSubmoduleChainBounded.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaRankSubmoduleChainBounded.lean#L28-L32

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Definitions.hex_fa.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteLengthLeviQuotientStatement
import Definitions.hex_2b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRankSubmoduleChainBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLRank GlobalTheory.SmGL
open GlobalTheory GlobalTheory.ThetaGLLayer

theorem GlobalTheory.ThetaGLLayer.exists_subrep_chain_bound {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} (h : HasFiniteLength π) :
    ∃ L : ℕ, ∀ (r : ℕ) (s : Fin r → Subrepresentation π), StrictMono s → r ≤ L := by sorry
