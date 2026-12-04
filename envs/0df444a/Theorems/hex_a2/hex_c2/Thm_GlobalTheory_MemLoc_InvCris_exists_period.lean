-- Prove2me | Theorems.hex_a2.hex_c2.Thm_GlobalTheory_MemLoc_InvCris_exists_period
-- name    : GlobalTheory.MemLoc.InvCris.exists_period
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:51:42.935154+00:00
-- url     : https://prove2.me/theorems/a2c20075-c855-52c7-8deb-8f1322381dea
-- title:
--   Inv Cris: exists period
-- statement:
--   The Inv Cris construction uses the exists period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisInvariantsBcrisEqMaxUnramified.lean#L127-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GaloisInvariantsBcrisEqMaxUnramified.lean#L127-L159

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_3b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusCommStatement
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLawsStatement
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcrisFrobeniusFixedFilZeroEqQpStatement
import Definitions.hex_11.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExtStatement
import Definitions.hex_f2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLawsStatement
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisInvariantsBcrisEqMaxUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.InvCris
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.MemLoc.InvCris.exists_period (σ : ↥(MaximalUnramifiedExtension l) →ₐ[ℚ_[l]] ↥(MaximalUnramifiedExtension l))
    (hσ : ∀ (c : ↥(MaximalUnramifiedExtension l)) (m : ℕ), 0 < m → ¬ l ∣ m → c ^ m = 1 → σ c = c ^ l) {N : ℕ} (hN : 0 < N) :
    ∃ ζ : ↥(MaximalUnramifiedExtension l), σ^[N] ζ = ζ ∧ ∀ i, 0 < i → i < N → σ^[i] ζ ≠ ζ := by sorry
