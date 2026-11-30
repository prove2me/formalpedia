-- Prove2me | Theorems.hex_4f.hex_30.Thm_UpperTheory_exists_limit_of_successive_diff_mem_filtration
-- name    : UpperTheory.exists_limit_of_successive_diff_mem_filtration
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:00.256553+00:00
-- url     : https://prove2.me/theorems/4f309ff3-84ec-4fdd-b159-48d213164c13
-- title:
--   Upper Theory: exists limit of successive diff mem filtration
-- statement:
--   The Upper Theory construction uses the exists limit of successive diff mem filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ExistsLimitOfSuccessiveDiffMemFiltration.lean#L7-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ExistsLimitOfSuccessiveDiffMemFiltration.lean#L7-L72

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_89.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoFinite
import Definitions.hex_a4.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ExistsLimitOfSuccessiveDiffMemFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.exists_limit_of_successive_diff_mem_filtration :
    ∀ (P : Type) [CommRing P] (m : Ideal P) [IsPrecomplete m P] (J : ℕ → Ideal P), (∀ N, m ^ (N + 1) ≤ J N) → (∀ N, J N ≤ J (N + 1) ⊔ m ^ (N + 1)) → ∀ (N₀ : ℕ) (p : ℕ → P), (∀ N, N₀ ≤ N → p (N + 1) - p N ∈ J N) → ∃ x : P, (∀ N, N₀ ≤ N → x - p N ∈ J N) ∧ x - p N₀ ∈ m ^ (N₀ + 1) := by sorry
