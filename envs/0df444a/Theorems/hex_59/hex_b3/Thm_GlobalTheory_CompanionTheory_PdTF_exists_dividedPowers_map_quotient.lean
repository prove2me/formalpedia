-- Prove2me | Theorems.hex_59.hex_b3.Thm_GlobalTheory_CompanionTheory_PdTF_exists_dividedPowers_map_quotient
-- name    : GlobalTheory.CompanionTheory.PdTF.exists_dividedPowers_map_quotient
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:51:16.232713+00:00
-- url     : https://prove2.me/theorems/59b3355d-e15b-5c52-8032-b05b7e032dce
-- title:
--   Pd TF: exists divided Powers map quotient
-- statement:
--   The Pd TF construction uses the exists divided Powers map quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerQuotientExists.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DividedPowerQuotientExists.lean#L9-L21

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_de.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerStructureExists
import Definitions.hex_b3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerQuotientExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PdTF

theorem GlobalTheory.CompanionTheory.PdTF.exists_dividedPowers_map_quotient {S : Type} [CommRing S] (hS : TF S) (I J : Ideal S)
    (hI : PdI I)
    (hJ : ∀ x ∈ I, x ∈ J → ∀ k : ℕ, k ≠ 0 → ∀ y : S, (k.factorial : S) * y = x ^ k → y ∈ J) :
    ∃ δ : DividedPowers (I.map (Ideal.Quotient.mk J)), IsPd (Ideal.Quotient.mk J) I δ := by sorry
