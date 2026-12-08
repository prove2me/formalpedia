-- Prove2me | Theorems.hex_50.hex_2c.Thm_UnivCQCoding_proposition_S_6
-- name    : UnivCQCoding.proposition_S_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:10.919091+00:00
-- url     : https://prove2.me/theorems/502cb673-146e-5248-a590-180b5567dac6
-- title:
--   Proposition S.6 — fixed-auxiliary-state converse $\limsup-\frac1n\log P_e^n\le H_\sigma(P,R)$
-- statement:
--   **Proposition S.6** (Fixed-auxiliary-state converse). Let $R>0$ be a target rate, $\{P_n\}$ a sequence of $n$-types with $P_n\to P$, and $\sigma$ a full-rank state on $\mathbb C^d$. Every sequence of constant-composition codes ($M_n\ge e^{nR}$ codewords of type $P_n$) with unitary-invariant POVM decoders satisfies
--
--   $$\limsup_{n\to\infty}-\frac1n\log P_e^n(P_n,R,W)\le H_\sigma(P,R).$$
--
--   Differences from the source:
--   - reading: $M_n:=2^{nR}$ (p. 2) with all logarithms natural (p. 7) → rates in nats: $M_n\ge e^{nR}$; reason: p. 7 states all logarithms are natural and Appendix C sizes sets as $e^{nR}$; with the literal $2^{nR}$ the effective rate would be $R\log2$ and the bound would fail
--   - generalization: $M_n$ fixed by the rate → any $M_n\ge e^{nR}$; reason: more messages only increase the error
--   - generalization: codebook as a set → a list of codewords; reason: converse over more codes
--   - encoding: error exponents $-\frac1n\log P_e$ with $-\log0=+\infty$ → values in `EReal`, `liminf`/`limsup` along `atTop`; reason: Lean convention for extended reals; same instances
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Proposition S.6, p. 14

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Proposition S.6** (Fixed-auxiliary-state converse; arXiv:2610.01941v1, Proposition S.6,
p. 14). Let `R > 0` be a target rate, `{Pₙ}` a sequence of `n`-types with `Pₙ → P`, and `σ` a
full-rank state. Then every sequence of constant-composition codes with unitary-invariant
decoders satisfies `limsup_{n→∞} −(1/n) log P_e^n(Pₙ,R,W) ≤ H_σ(P,R)` (B26).

A code of block length `n`: `Mₙ ≥ e^{nR}` codewords (a list, all of type `Pₙ`) and a POVM decoder
on `(ℂ^d)^{⊗n}` that is unitary invariant (eq. (4)); natural logarithms; exponents in `EReal`. -/
theorem proposition_S_6 {X : Type*} [Fintype X] [DecidableEq X] (d : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (Pn : ℕ → X → ℝ) (hPn : Filter.Tendsto Pn Filter.atTop (nhds P))
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosDef) (hσtr : σ.trace = 1)
    (R : ℝ) (hR : 0 < R)
    (M : ℕ → ℕ) (hM : ∀ n : ℕ, Real.exp ((n : ℝ) * R) ≤ (M n : ℝ))
    (word : (n : ℕ) → Fin (M n) → Fin n → X) (hword : ∀ n m, HasType (word n m) (Pn n))
    (dec : (n : ℕ) → Fin (M n) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hdec : ∀ n, IsPOVM (dec n)) (hinv : ∀ n, IsUnitaryInvariant (dec n)) :
    Filter.limsup (fun n => errExp n (errProb W (word n) (dec n))) Filter.atTop ≤
      hoeffdingH P W σ R := by sorry

end UnivCQCoding
