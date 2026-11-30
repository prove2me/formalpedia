-- Prove2me | Theorems.hex_92.hex_83.Thm_SNumbers_norm_DiagCLMpq_eq
-- name    : SNumbers.norm_DiagCLMpq_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T05:25:42.48642+00:00
-- url     : https://prove2.me/theorems/92835b26-36e8-481c-8b9b-b1ee31eea030
-- title:
--   SNumbers: norm Diag CLMpq eq
-- statement:
--   **Operator norm** (the `n = 0` case): `‖D_σ‖ = (∑_i ‖σ_i‖^r)^{1/r} = ‖σ‖_{ℓ^r}`,
--   for a diagonal non-increasing in modulus.
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Examples/DiagonalMatrices.lean#L857-L864
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Examples/DiagonalMatrices.lean#L857-L864

module
public import Definitions.hex_73.hex_48.Def_SNumbers_Approximation
public import Definitions.hex_ab.hex_cb.Def_SNumbers_Bernstein
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
public import Definitions.hex_14.hex_0c.Def_SNumbers_Kolmogorov
public import Definitions.hex_c5.hex_c4.Def_SNumbers_Hilbert
public import Definitions.hex_d9.hex_38.Def_SNumbers_PiLpCoordinates
public import Definitions.hex_d6.hex_fc.Def_SNumbers_Examples_FlatnessLemmas
public import Definitions.hex_25.hex_0c.Def_SNumbers_Examples_Identity
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.MeanInequalities
public import Definitions.hex_0f.hex_2c.Def_SNumbers_Examples_DiagonalMatrices
set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped ENNReal
open ContinuousLinearMap
open SNumbers
variable {𝕜 : Type u} [RCLike 𝕜] {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

theorem SNumbers.norm_DiagCLMpq_eq [NeZero m] (hpq : p < q) (hq : q ≠ ∞) (σ : Fin m → 𝕜)
    (hσ : _root_.Antitone fun i => ‖σ i‖) :
    ‖DiagCLMpq p q σ‖ = (∑ i, ‖σ i‖ ^ diagExp p q) ^ (1 / diagExp p q) := by sorry
