-- Prove2me | Theorems.hex_a3.hex_9b.Thm_SYK_CLT_Rademacher_even_sum_rademacher_moment
-- name    : SYK.CLT.Rademacher.even_sum_rademacher_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:41.48798+00:00
-- url     : https://prove2.me/theorems/a39b5f9b-0a91-5300-8a51-302ee857a0fa
-- title:
--   Rademacher: even sum rademacher moment
-- statement:
--   `eq:even-sum-Rademacher-moment`: the factorial-weighted sum over even
--   multi-indices equals the corresponding Rademacher moment divided by `r!`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L206-L225
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L206-L225

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SYK.GaussianChaos
open SYK SYK.CLT SYK.CLT.Rademacher
open scoped Classical

theorem SYK.CLT.Rademacher.even_sum_rademacher_moment (N q r : ℕ) :
    (∑ α ∈ (multiIndicesOfDegree (ι := InteractionIndex N q) r).filter IsEvenMultiIndex,
      (∏ I : InteractionIndex N q, ((α I).factorial : ℝ))⁻¹) =
      ((r.factorial : ℝ)⁻¹ * radE N (fun ε => chaos N q ε ^ r)) := by sorry
