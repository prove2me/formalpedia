-- Prove2me | Theorems.hex_ba.hex_93.Thm_GlobalTheory_CompanionTheory_EtaleLift_exists_etale_lift_of_surjective
-- name    : GlobalTheory.CompanionTheory.EtaleLift.exists_etale_lift_of_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:59.85192+00:00
-- url     : https://prove2.me/theorems/ba936c06-ac9c-5c86-ae43-2b46a7a1a994
-- title:
--   Etale Lift: exists etale lift of surjective
-- statement:
--   The Etale Lift construction uses the exists etale lift of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEtaleLiftOfSurjective.lean#L43-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEtaleLiftOfSurjective.lean#L43-L106

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleLift
open TensorProduct

theorem GlobalTheory.CompanionTheory.EtaleLift.exists_etale_lift_of_surjective {Q Qb : Type} [CommRing Q] [CommRing Qb] [Algebra Q Qb]
    (hs : Function.Surjective (algebraMap Q Qb))
    (A0 : Type) [CommRing A0] [Algebra Qb A0] [hE : Algebra.Etale Qb A0] :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra Q D), Algebra.Etale Q D ∧
      Nonempty (Qb ⊗[Q] D ≃ₐ[Qb] A0) := by sorry
