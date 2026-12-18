-- Prove2me | Theorems.hex_96.hex_c3.Thm_StreamDQI_lemma_C_4
-- name    : StreamDQI.lemma_C_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:11.269771+00:00
-- url     : https://prove2.me/theorems/96c3752d-aeba-54f6-a966-f6c42d46252e
-- title:
--   Lemma C.4 (p. 40): rectangular monomial space: Y-degree, specialization degree and dimension
-- statement:
--   Let $K\ge2$, $r\ge\ell\ge1$, reals $s>0$, $A\ge0$, and $T\subseteq\mathbb Z_{\ge0}^{r-\ell}$ finite with $|v|\le A$ on $T$; $\mathcal Q$ is the span of $X^{d_X}\prod_{j=0}^\ell Y_j^{e_j}Y^v$ ($v\in T$, integers $0\le e_j\le s$, $0\le d_X<(K-1)s$). Then (1) every $Q\in\mathcal Q$ has total $Y$-degree at most $A+(\ell+1)s$, hence $\deg_{Y_j}Q\le A+(\ell+1)s$; (2) for $Q\in\mathcal Q$ and $\deg P\le K-1$, $\deg_XQ(X,P,P^{(1)},\dots,P^{(r)})<(K-1)(A+(\ell+2)s)$; (3) $\dim\mathcal Q=\lceil(K-1)s\rceil(\lfloor s\rfloor+1)^{\ell+1}|T|\ge(K-1)s^{\ell+2}|T|$.
--
--   Differences from the source:
--   - encoding: deg_X of Q(X, P, …, P^{(r)}) (undefined or −∞ for the zero polynomial) → natDegree, which is 0 for the zero polynomial; reason: the bound (K − 1)(A + (ℓ + 2)s) is positive (K ≥ 2, s > 0), so the zero specialization satisfies it under either convention
-- source:
--   arXiv:2610.01902v2, Lemma C.4, p. 40

import Mathlib
import Definitions.hex_65.hex_90.Def_StreamDQI_Interpolation

set_option autoImplicit false

open Polynomial

namespace StreamDQI

/-- **Lemma C.4** ([BCP+26, Lemma 3.2] and [Jer26, Lemma 3.3]; arXiv:2610.01902v2, p. 40). Let
`K ≥ 2`, `r ≥ ℓ ≥ 1`, reals `s > 0`, `A ≥ 0`, and a finite `T ⊆ ℤ_{≥0}^{r−ℓ}` with `|v| ≤ A` on
`T`. Let `Q` be the span of the monomials `X^{d_X} ∏_{j=0}^{ℓ} Y_j^{e_j} Y^v` (`v ∈ T`, integers
`0 ≤ e_j ≤ s`, `0 ≤ d_X < (K − 1)s`). Then
1. every `Q ∈ Q` has total `Y`-degree at most `A + (ℓ + 1)s`, hence `deg_{Y_j} Q ≤ A + (ℓ + 1)s`;
2. for `Q ∈ Q` and `deg P ≤ K − 1`, `deg_X Q(X, P, P^{(1)}, …, P^{(r)}) < (K − 1)(A + (ℓ + 2)s)`;
3. `dim Q = ⌈(K − 1)s⌉ (⌊s⌋ + 1)^{ℓ+1} |T| ≥ (K − 1) s^{ℓ+2} |T|`. -/
theorem lemma_C_4 (q K r ℓ : ℕ) [Fact q.Prime] (hK : 2 ≤ K) (hℓ : 1 ≤ ℓ) (hr : ℓ ≤ r)
    (s A : ℝ) (hs : 0 < s) (hA : 0 ≤ A) (T : Finset (Fin (r - ℓ) → ℕ))
    (hT : ∀ v ∈ T, (absV v : ℝ) ≤ A) :
    (∀ Q ∈ rectSpace q r ℓ K s T, (totalYDeg Q : ℝ) ≤ A + ((ℓ : ℝ) + 1) * s ∧
      ∀ j : Fin (r + 1), (MvPolynomial.degreeOf (some j) Q : ℝ) ≤ A + ((ℓ : ℝ) + 1) * s) ∧
    (∀ Q ∈ rectSpace q r ℓ K s T, ∀ P : (ZMod q)[X], P.natDegree ≤ K - 1 →
      ((specialize P Q).natDegree : ℝ) < ((K : ℝ) - 1) * (A + ((ℓ : ℝ) + 2) * s)) ∧
    ((Module.finrank (ZMod q) (rectSpace q r ℓ K s T) : ℝ) =
        (⌈((K : ℝ) - 1) * s⌉₊ : ℝ) * ((⌊s⌋₊ : ℝ) + 1) ^ (ℓ + 1) * (T.card : ℝ) ∧
      ((K : ℝ) - 1) * s ^ (ℓ + 2) * (T.card : ℝ) ≤
        (⌈((K : ℝ) - 1) * s⌉₊ : ℝ) * ((⌊s⌋₊ : ℝ) + 1) ^ (ℓ + 1) * (T.card : ℝ)) := by sorry

end StreamDQI
