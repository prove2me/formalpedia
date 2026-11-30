-- Prove2me | Theorems.hex_ac.hex_c3.Thm_GlobalTheory_CompanionTheory_CompIdeal_mem_compI_iff
-- name    : GlobalTheory.CompanionTheory.CompIdeal.mem_compI_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:25:19.682147+00:00
-- url     : https://prove2.me/theorems/acc3528a-9530-5f68-856c-7053067c33d2
-- title:
--   Comp Ideal: mem comp I iff
-- statement:
--   The Comp Ideal construction uses the mem comp I iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIdempotentComplementIff.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemIdempotentComplementIff.lean#L8-L40

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_d2.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompIdeal

theorem GlobalTheory.CompanionTheory.CompIdeal.mem_compI_iff : ∀ {S : Type} [CommRing S] (P : Ideal S), P.IsPrime → ∀ x : S,
    x ∈ compI P ↔ ∃ e, IsIdempotentElem e ∧ e ∉ P ∧ e * x = 0 := by sorry
