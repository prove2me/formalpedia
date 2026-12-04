-- Prove2me | Theorems.hex_c1.hex_8a.Thm_GlobalTheory_PMon_Ram_card_le_jumpSum_wild_of_exponent
-- name    : GlobalTheory.PMon.Ram.card_le_jumpSum_wild_of_exponent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:47:26.771008+00:00
-- url     : https://prove2.me/theorems/c18a74aa-f6f6-592c-b42b-73dd34e08439
-- title:
--   Ram: card le jump Sum wild of exponent
-- statement:
--   The Ram construction uses the card le jump Sum wild of exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeWildJumpSumTotallyRamified.lean#L11-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLeWildJumpSumTotallyRamified.lean#L11-L52

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardMulLeJumpSumOfMemUpperRamificationNotMemStatement
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationOfPrimeOfGaloisExtensionStatement
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperRamificationGroupOneEqTopOfExponentPrimeStatement
import Definitions.hex_12.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeWildJumpSumTotallyRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.card_le_jumpSum_wild_of_exponent :
    ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L]
      [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
      [FiniteDimensional F L] [IsGalois F L] (p E : ℕ) (B : Subgroup (L ≃ₐ[F] L)), p.Prime → 0 < E →
      lowerRamificationGroup F L 0 = ⊤ → OrdIs L p E → (∀ σ τ : L ≃ₐ[F] L, σ * τ * σ⁻¹ * τ⁻¹ ∈ B) →
      (∀ σ : L ≃ₐ[F] L, σ ^ p ∈ B) → B ≠ ⊤ → Nat.card (L ≃ₐ[F] L) ≤ jumpSum (wild F L) ⊤ B := by sorry
