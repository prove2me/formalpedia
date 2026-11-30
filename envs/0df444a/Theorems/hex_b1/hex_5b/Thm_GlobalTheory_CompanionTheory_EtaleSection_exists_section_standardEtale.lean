-- Prove2me | Theorems.hex_b1.hex_5b.Thm_GlobalTheory_CompanionTheory_EtaleSection_exists_section_standardEtale
-- name    : GlobalTheory.CompanionTheory.EtaleSection.exists_section_standardEtale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:55:06.094138+00:00
-- url     : https://prove2.me/theorems/b15b9c2f-5ceb-4157-bb64-8cc550f4a964
-- title:
--   Etale Section: exists section standard Etale
-- statement:
--   The Etale Section construction uses the exists section standard Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardEtaleLocalSection.lean#L23-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardEtaleLocalSection.lean#L23-L91

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_e3.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyClosedPolynomialSplitsStatement
import Definitions.hex_f1.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardEtaleLocalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleSection

theorem GlobalTheory.CompanionTheory.EtaleSection.exists_section_standardEtale : ∀ {S : Type} [CommRing S] , Aic S → Loc S →
    ∀ (B : Type) [CommRing B] [Algebra S B] [Algebra.IsStandardEtale S B] (Q : Ideal B), Q.IsPrime →
    (Q.comap (algebraMap S B)).IsMaximal →
    ∃ e : S, IsIdempotentElem e ∧ e ∉ Q.comap (algebraMap S B) ∧
      Nonempty (B →ₐ[S] Localization.Away e) := by sorry
