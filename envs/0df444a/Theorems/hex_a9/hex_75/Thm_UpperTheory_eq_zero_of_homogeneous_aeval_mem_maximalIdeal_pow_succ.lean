-- Prove2me | Theorems.hex_a9.hex_75.Thm_UpperTheory_eq_zero_of_homogeneous_aeval_mem_maximalIdeal_pow_succ
-- name    : UpperTheory.eq_zero_of_homogeneous_aeval_mem_maximalIdeal_pow_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:31:20.580787+00:00
-- url     : https://prove2.me/theorems/a975a0b7-0afc-590f-ac39-02dfb38b189c
-- title:
--   Upper Theory: eq zero of homogeneous aeval mem maximal Ideal pow succ
-- statement:
--   The Upper Theory construction uses the eq zero of homogeneous aeval mem maximal Ideal pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/EqZeroOfHomogeneousAevalMemMaximalIdealPowSucc.lean#L65-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/EqZeroOfHomogeneousAevalMemMaximalIdealPowSucc.lean#L65-L124

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_83.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_EqZeroOfHomogeneousAevalMemMaximalIdealPowSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg

theorem UpperTheory.eq_zero_of_homogeneous_aeval_mem_maximalIdeal_pow_succ :
    ∀ (O E : Type) [CommRing O] [IsDomain O] [Field E] [Algebra O E] [IsFractionRing O E] (n : ℕ) (u : Fin n → MvPowerSeries (Fin n) E) (c : O), c ≠ 0 → (∀ i, u i - c • MvPowerSeries.X i ∈ maximalIdeal (MvPowerSeries (Fin n) E) ^ 2) → ∀ (N : ℕ) (h : MvPolynomial (Fin n) O), h.IsHomogeneous N → MvPolynomial.aeval u h ∈ maximalIdeal (MvPowerSeries (Fin n) E) ^ (N + 1) → h = 0 := by sorry
