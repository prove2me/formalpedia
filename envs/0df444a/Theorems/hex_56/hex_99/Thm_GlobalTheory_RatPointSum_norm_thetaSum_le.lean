-- Prove2me | Theorems.hex_56.hex_99.Thm_GlobalTheory_RatPointSum_norm_thetaSum_le
-- name    : GlobalTheory.RatPointSum.norm_thetaSum_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:46:44.428129+00:00
-- url     : https://prove2.me/theorems/56991401-f663-5e5a-b4e8-bb209448d82b
-- title:
--   Rat Point Sum: norm theta Sum le
-- statement:
--   The Rat Point Sum construction uses the norm theta Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMixedEmbeddingNatMulLe.lean#L34-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMixedEmbeddingNatMulLe.lean#L34-L95

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open scoped Classical
open GlobalTheory.RatPointSum

theorem GlobalTheory.RatPointSum.norm_thetaSum_le : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ],
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (M : ℕ) (B : ℝ) (Ψ : (κ → AdeleRing (𝓞 F) F) → ℂ), 1 ≤ M →
      (∀ ξ : κ → F, Ψ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i)) ≠ 0 → ∀ i, ∃ o : 𝓞 F, (M : F) * ξ i = o) →
      (∀ ξ : κ → F, ‖Ψ (fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i))‖ *
        (1 + ∑ i, ∑ w : InfinitePlace F, w (ξ i)) ^ N ≤ B) →
      ‖GlobalTheory.WeilM.thetaSum F Ψ‖ ≤ C * B * (M : ℝ) ^ N := by sorry
