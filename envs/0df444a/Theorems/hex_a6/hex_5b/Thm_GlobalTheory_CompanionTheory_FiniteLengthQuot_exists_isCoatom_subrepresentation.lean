-- Prove2me | Theorems.hex_a6.hex_5b.Thm_GlobalTheory_CompanionTheory_FiniteLengthQuot_exists_isCoatom_subrepresentation
-- name    : GlobalTheory.CompanionTheory.FiniteLengthQuot.exists_isCoatom_subrepresentation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:21:22.625789+00:00
-- url     : https://prove2.me/theorems/a65b2481-1883-5076-98d0-de0fbcb71620
-- title:
--   Finite Length Quot: exists is Coatom subrepresentation
-- statement:
--   The Finite Length Quot construction uses the exists is Coatom subrepresentation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthExistsCoatom.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLengthExistsCoatom.lean#L10-L23

import Mathlib
import Definitions.hex_8d.hex_67.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyExhaustion_PropsExh
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_ae.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthExistsCoatom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FiniteLengthQuot

theorem GlobalTheory.CompanionTheory.FiniteLengthQuot.exists_isCoatom_subrepresentation :
    ∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      HasFiniteLength ρ → Nontrivial V → ∃ S : Subrepresentation ρ, IsCoatom S := by sorry
