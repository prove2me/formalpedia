-- Prove2me | Theorems.hex_b1.hex_f8.Thm_TTIDecodePTAS_sec5_half_distance
-- name    : TTIDecodePTAS.sec5_half_distance
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:41.987622+00:00
-- url     : https://prove2.me/theorems/b1f8adcb-6d2e-5cd4-8f8f-574e046ccc00
-- title:
--   The derandomized PTAS corrects every error of weight at most $(1-\varepsilon)d/2$ (Sec. V)
-- statement:
--   For every 2D TTI code there is a constant $K$ such that for every $\varepsilon>0$ there are a constant $C_\varepsilon$ and a deterministic program of the logarithmic-cost RAM with the following property. For every $L\ge2$ and every error $e$ of weight at most $(1-\varepsilon)d/2$, where $d$ is the code distance (that is, $2|e|\le(1-\varepsilon)|\ell|$ for every logical operator $\ell$), the program, given the syndrome of $e$, halts within logarithmic cost
--   $$C_\varepsilon\,L^4(\log_2L)^{K/\min(\varepsilon,1)}$$
--   with an output $e'$ that **corrects** $e$: $e'+e$ lies in the stabilizer group.
--
--   This is the half-distance guarantee the paper highlights for the 2D color code.
--
--   Differences from the source:
--   - generalization: the 2D color code → every 2D TTI code (IsTwoDimTTI); reason: the argument |e + e′| ≤ (2+ε)(1−ε)d/2 < d uses nothing specific to the color code, and the color code is a 2D TTI code
--   - reading: "explicit, computationally efficient decoder" → a deterministic program of the logarithmic-cost RAM within C_ε L⁴(log₂ L)^{K/min(ε,1)} (the derandomized bound of Theorem 1); "corrects" → e′ + e ∈ stabilizer group; reason: the consequence is drawn from Theorem 1's derandomized decoder
--   - reading: weight up to (1−ε)d/2 → 2|e| ≤ (1−ε)|ℓ| for every logical operator ℓ; reason: d is the least weight of a logical operator (⊤ if there is none)
--   - generalization: ε ∈ (0,1) → every ε > 0; reason: for ε ≥ 1 the hypothesis allows only e = 0 when logical operators exist, and every zero-syndrome residual is a stabilizer otherwise
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Sec. V, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_a4.hex_e4.Def_TTIDecodePTAS_Decoder

namespace TTIDecodePTAS

/-- **Sec. V consequence** (p. 10). For every 2D TTI code there is a constant `K` such that for
every `ε > 0` there is a deterministic program, running in logarithmic cost
`C_ε L⁴ (log₂ L)^{K/min(ε,1)}`, that corrects every error `e` of weight at most `(1 − ε)d/2`
(`d` the code distance; i.e. `2|e| ≤ (1 − ε)|ℓ|` for every logical operator `ℓ`): the output `e′`
satisfies `e′ + e ∈` stabilizer group, for every `L ≥ 2`. -/
theorem sec5_half_distance (C : TTICode) (hC : IsTwoDimTTI C) :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (Cε : ℝ) (prog : List MinrankTW.Instr),
      ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ e : Err L C.q,
        (∀ ℓ : Err L C.q, IsLogical C L ℓ → 2 * (weight e : ℝ) ≤ (1 - ε) * weight ℓ) →
        MinrankTW.HaltsWithin prog (CountingLinExt33.inputMem (encodeInput C L (syndrome C e)))
          ⌊Cε * (L : ℝ) ^ 4 * (Real.logb 2 L) ^ (K / min ε 1)⌋₊
          (fun mem => decodeOutput C L mem + e ∈ stabGroup C L) := by sorry

end TTIDecodePTAS
