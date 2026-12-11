-- Prove2me | Theorems.hex_57.hex_22.Thm_GlobalTheory_Poinc_Span_pow_dvd_all
-- name    : GlobalTheory.Poinc.Span.pow_dvd_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T13:00:23.068912+00:00
-- url     : https://prove2.me/theorems/5722e96b-75d3-5a37-9bd5-175f576d94f2
-- title:
--   Span: pow dvd all
-- statement:
--   The Span construction uses the pow dvd all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmBilinFormEqZeroOfWeightedQuadraticSumLifts.lean#L73-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmBilinFormEqZeroOfWeightedQuadraticSumLifts.lean#L73-L100

import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_b6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmBilinFormEqZeroOfWeightedQuadraticSumLifts
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Span

theorem GlobalTheory.Poinc.Span.pow_dvd_all {s r : ℕ} (W : Matrix (Fin s) (Fin s) ℤ) (N : ℕ) [NeZero N]
    (hε : ∃ ε : Fin s → ℤ, Nat.Coprime N (2 * (∑ u, ∑ v, W u v * ε u * ε v).natAbs))
    (μ : (Fin s → Fin r → ZMod N) → (Fin s → Fin r → ℤ)) (hμ : ∀ c u i, ((μ c u i : ℤ) : ZMod N) = c u i)
    (k : ℕ) : ∀ b : LinearMap.BilinForm ℤ (Fin r → ℤ), (∀ x y, b x y = b y x) → (∀ c, qW W b (μ c) = 0) →
      ∀ x z, (N : ℤ) ^ k ∣ b x z := by sorry
