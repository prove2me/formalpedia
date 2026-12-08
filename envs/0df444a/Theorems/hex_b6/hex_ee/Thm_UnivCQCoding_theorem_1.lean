-- Prove2me | Theorems.hex_b6.hex_ee.Thm_UnivCQCoding_theorem_1
-- name    : UnivCQCoding.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:17.708483+00:00
-- url     : https://prove2.me/theorems/b6eea207-e609-5f41-9c79-e7f922ede513
-- title:
--   Theorem 1 — unitary-invariant sphere-packing bound for constant-composition codebooks (sandwiched Augustin information)
-- statement:
--   **Theorem 1** (Unitary-invariant sphere-packing bound for constant-composition codebooks). Let $P_n$ be the $n$-type from which the codewords are drawn, converging to a fixed probability distribution $P$, and $W:\mathcal X\to\mathrm D(H)$ a classical-quantum channel, $H=\mathbb C^d$. Then, for any coding scheme with a unitary-invariant decoder,
--
--   $$\limsup_{n\to\infty}-\frac1n\log P_e^n(P_n,R,W)\le\sup_{1/2\le\alpha<1}\frac{\alpha-1}\alpha\big(R-\tilde I^{\rm Aug}_\alpha(P;W)\big)$$
--
--   in the high-rate regime $R_{\rm crit}(P)\le R\le I(P;W)$, where $R>0$ is the target rate, $\tilde I^{\rm Aug}_\alpha$ the sandwiched Rényi Augustin information and $R_{\rm crit}(P)=A'_-(1)$, $A(s)=s\tilde I^{\rm Aug}_{1/(1+s)}(P;W)$ (B32).
--
--   A coding scheme is, for every $n$, a list of $M_n\ge e^{nR}$ codewords of type $P_n$ and a POVM $\{\Lambda_n(m)\}$ on $(\mathbb C^d)^{\otimes n}$ with $(U^\dagger)^{\otimes n}\Lambda_n(m)U^{\otimes n}=\Lambda_n(m)$ for every unitary $U$ (eq. (4)).
--
--   Differences from the source:
--   - reading: "for the high-rate regime above a certain critical rate $R_{\rm crit}\le R$" (critical rate not named) → $R_{\rm crit}(P)\le R\le I(P;W)$ with $R_{\rm crit}(P)=A'_-(1)$, $A(s)=s\tilde I^{\rm Aug}_{1/(1+s)}(P;W)$; reason: (B32), p. 15, names the critical rate, and pp. 2-3 define the high-rate regime as $R_{\rm crit}\le R\le I(P;W)$; both endpoints are kept although the proof (B50) is written for the open interval. (B32) prints "right-hand deriverate" for $A'_-(1)$, which is the left derivative
--   - reading: target rate $R$ (Theorem 1 states no sign) → $0<R$; reason: Appendix B, where Theorem 1 is proved, fixes "$R>0$ the target rate" (Proposition S.6, p. 14; Lemma S.8, p. 16)
--   - reading: $M_n:=2^{nR}$ (p. 2) with all logarithms natural (p. 7) → rates in nats: $M_n\ge e^{nR}$; reason: p. 7 states all logarithms are natural and Appendix C sizes sets as $e^{nR}$; with the literal $2^{nR}$ the effective rate would be $R\log2$ and the bound would fail
--   - generalization: $M_n$ fixed by the rate → any $M_n\ge e^{nR}$; reason: more messages only increase the error, and the paper's $M_n=\lceil e^{nR}\rceil$ is a special case
--   - generalization: codebook $\mathcal C_n=\{x^n(1),\dots,x^n(M_n)\}\subseteq\mathcal X^n$ → a list of codewords (repetitions allowed); reason: a converse over more codes; codebooks with distinct codewords are a special case
--   - encoding: $R_{\rm crit}(P)=A'_-(1)$ → $\inf_{0\le s<1}(A(1)-A(s))/(1-s)$; reason: $A$ is concave (p. 15), so its chord slopes to $s=1$ decrease to the left derivative; avoids a junk derivative value
--   - encoding: $P_n$ an $n$-type, $P$ a probability distribution → every codeword has type $P_n$; $P_n\to P$; reason: a string's type is an $n$-type, and a limit of probability vectors is one
--   - encoding: error exponents $-\frac1n\log P_e$ with $-\log0=+\infty$ → values in `EReal`, `liminf`/`limsup` along `atTop`; reason: Lean convention for extended reals; same instances
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Theorem 1, p. 3

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Theorem 1** (Unitary-invariant sphere-packing bound for constant-composition codebooks;
arXiv:2610.01941v1, Theorem 1, p. 3). Let `Pₙ` be the `n`-type from which the codewords are
drawn, converging to a fixed probability distribution `P`, and `W : X → D(H)` a
classical-quantum channel. Then, for any coding scheme with a unitary-invariant decoder,
`limsup_{n→∞} −(1/n) log P_e^n(Pₙ,R,W) ≤ sup_{1/2≤α<1} ((α−1)/α)(R − Ĩ^Aug_α(P;W))` (5)
for the high-rate regime `R_crit(P) ≤ R ≤ I(P;W)` (pp. 2-3).

`H = ℂ^d`. A coding scheme: for every `n`, `Mₙ ≥ e^{nR}` codewords (a list, all of type `Pₙ`)
and a POVM decoder on `(ℂ^d)^{⊗n}` with `(U^†)^{⊗n} Λₙ(m) U^{⊗n} = Λₙ(m)` for every unitary `U`
(eq. (4)). `Ĩ^Aug_α` is the sandwiched Rényi Augustin information (A12), `R_crit(P)` the
critical rate (B32), `R > 0` the target rate (Appendix B). Natural logarithms; `EReal`. -/
theorem theorem_1 {X : Type*} [Fintype X] [DecidableEq X] (d : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (Pn : ℕ → X → ℝ)
    (hPn : Filter.Tendsto Pn Filter.atTop (nhds P))
    (R : ℝ) (hR : 0 < R) (hRcrit : critRate P W ≤ (R : EReal)) (hRI : R ≤ mutualInfo P W)
    (M : ℕ → ℕ) (hM : ∀ n : ℕ, Real.exp ((n : ℝ) * R) ≤ (M n : ℝ))
    (word : (n : ℕ) → Fin (M n) → Fin n → X) (hword : ∀ n m, HasType (word n m) (Pn n))
    (dec : (n : ℕ) → Fin (M n) → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hdec : ∀ n, IsPOVM (dec n)) (hinv : ∀ n, IsUnitaryInvariant (dec n)) :
    Filter.limsup (fun n => errExp n (errProb W (word n) (dec n))) Filter.atTop ≤
      ⨆ α : Set.Ico (1 / 2 : ℝ) 1,
        (((α - 1) / α : ℝ) : EReal) * ((R : EReal) - augSandwiched α P W) := by sorry

end UnivCQCoding
