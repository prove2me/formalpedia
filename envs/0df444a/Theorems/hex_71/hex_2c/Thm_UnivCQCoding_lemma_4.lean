-- Prove2me | Theorems.hex_71.hex_2c.Thm_UnivCQCoding_lemma_4
-- name    : UnivCQCoding.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:56.402762+00:00
-- url     : https://prove2.me/theorems/712c0497-bd70-5b9f-9c03-07174426abf1
-- title:
--   Lemma 4 — inf over θ of the pointwise lower exponents equals the worst-case-phase exponent
-- statement:
--   **Lemma 4** (A fixed phase). For every $0<p<1/2$ and every sequence of codes independent of $\theta$ for the phase-rotated channel (7), with error defined by (8),
--
--   $$\inf_{\theta\in[0,2\pi]}\liminf_n-\frac1n\log P_e^n(W_\theta)=\liminf_n-\frac1n\log\max_{\theta\in[0,2\pi]}P_e^n(W_\theta).$$
--
--   A code sequence is, for every $n$, a list of $M_n$ words in $\{+,-\}^n$ and a POVM on $(\mathbb C^2)^{\otimes n}$; no rate is assumed. Both sides may be $+\infty$.
--
--   Differences from the source:
--   - generalization: codes of $M_n$ distinct words (p. 7) → any list of words; reason: the identity concerns every code sequence; distinct words are a special case and the proof does not use them
--   - encoding: $\max_\theta$ → supremum over $\theta\in[0,2\pi]$; reason: continuity in $\theta$ on a compact interval
--   - encoding: error exponents $-\frac1n\log P_e$ with $-\log0=+\infty$ → values in `EReal`, `liminf`/`limsup` along `atTop`; reason: Lean convention for extended reals; same instances
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Lemma 4, p. 8

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_22.hex_51.Def_UnivCQCoding_PhaseQubit

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Lemma 4** (A fixed phase; arXiv:2610.01941v1, Lemma 4, p. 8). For every sequence of codes
independent of `θ` for the phase-rotated channel (7), with error defined by (8),
`inf_{θ∈[0,2π]} liminf_n −(1/n) log P_e^n(W_θ) = liminf_n −(1/n) log max_{θ∈[0,2π]} P_e^n(W_θ)`.

Any `0 < p < 1/2`; no rate assumption. A code sequence is, for every `n`, a list of `Mₙ` words in
`{+,−}ⁿ` and a POVM on `(ℂ²)^{⊗n}`, none depending on `θ`. Exponents in `EReal`
(`−log 0 = +∞`); `max_θ` is the supremum over `θ ∈ [0, 2π]`. -/
theorem lemma_4 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (M : ℕ → ℕ) (word : (n : ℕ) → Fin (M n) → Fin n → Bool)
    (dec : (n : ℕ) → Fin (M n) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hdec : ∀ n, IsPOVM (dec n)) :
    (⨅ θ : Set.Icc (0 : ℝ) (2 * Real.pi),
        Filter.liminf (fun n => errExp n (errProb (phaseChannel p θ) (word n) (dec n)))
          Filter.atTop) =
      Filter.liminf (fun n => errExp n
        (⨆ θ : Set.Icc (0 : ℝ) (2 * Real.pi),
          errProb (phaseChannel p θ) (word n) (dec n))) Filter.atTop := by sorry

end UnivCQCoding
