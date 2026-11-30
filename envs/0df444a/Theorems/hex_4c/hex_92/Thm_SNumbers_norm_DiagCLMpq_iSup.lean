-- Prove2me | Theorems.hex_4c.hex_92.Thm_SNumbers_norm_DiagCLMpq_iSup
-- name    : SNumbers.norm_DiagCLMpq_iSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T05:25:33.867172+00:00
-- url     : https://prove2.me/theorems/4c92d739-40a1-51a7-849c-c285cbc8243e
-- title:
--   SNumbers: norm Diag CLMpq i Sup
-- statement:
--   **Operator norm for `q ≤ p`**: `‖D_σ : ℓ^q_m → ℓ^p_m‖ = ⨆ i, ‖σ i‖`, the
--   largest diagonal modulus (`= ‖σ‖_{ℓ^∞}`; `⨆` is the supremum).
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Examples/DiagonalMatrices.lean#L990-L1011
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/Examples/DiagonalMatrices.lean#L990-L1011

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

theorem SNumbers.norm_DiagCLMpq_iSup [Nonempty (Fin m)] (hqp : q ≤ p) (σ : Fin m → 𝕜) :
    ‖DiagCLMpq p q σ‖ = ⨆ i, ‖σ i‖ := by sorry
