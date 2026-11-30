-- Prove2me | Theorems.hex_77.hex_28.Thm_GlobalTheory_CompanionTheory_EtaleSections_exists_algHom_away_of_etale
-- name    : GlobalTheory.CompanionTheory.EtaleSections.exists_algHom_away_of_etale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:57:47.073571+00:00
-- url     : https://prove2.me/theorems/7728265f-1d2d-5d7e-9bc7-e01563b82707
-- title:
--   Etale Sections: exists alg Hom away of etale
-- statement:
--   The Etale Sections construction uses the exists alg Hom away of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleSurjectiveLocalSection.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleSurjectiveLocalSection.lean#L9-L27

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_f1.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardEtaleLocalSection
import Definitions.hex_7d.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleSurjectiveLocalSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleSections

theorem GlobalTheory.CompanionTheory.EtaleSections.exists_algHom_away_of_etale {S : Type} [CommRing S] (hA : Aic S) (hL : Loc S)
    (B : Type) [CommRing B] [Algebra S B] [Algebra.Etale S B] (Q : Ideal B) [hQ : Q.IsPrime]
    (hm : (Q.comap (algebraMap S B)).IsMaximal) :
    ∃ e : S, IsIdempotentElem e ∧ e ∉ Q.comap (algebraMap S B) ∧
      Nonempty (B →ₐ[S] Localization.Away e) := by sorry
