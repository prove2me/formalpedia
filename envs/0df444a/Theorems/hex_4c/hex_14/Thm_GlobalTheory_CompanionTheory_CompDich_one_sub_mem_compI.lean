-- Prove2me | Theorems.hex_4c.hex_14.Thm_GlobalTheory_CompanionTheory_CompDich_one_sub_mem_compI
-- name    : GlobalTheory.CompanionTheory.CompDich.one_sub_mem_compI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:29.978912+00:00
-- url     : https://prove2.me/theorems/4c14f315-8b7a-5554-b744-ed5fb1d2de01
-- title:
--   Comp Dich: one sub mem comp I
-- statement:
--   The Comp Dich construction uses the one sub mem comp I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationDichotomy.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationDichotomy.lean#L9-L14

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_d2.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIff
import Definitions.hex_01.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompDich

theorem GlobalTheory.CompanionTheory.CompDich.one_sub_mem_compI {S : Type} [CommRing S] {P : Ideal S} (hP : P.IsPrime) {e : S}
    (he : IsIdempotentElem e) (heP : e ∉ P) : 1 - e ∈ compI P := by sorry
