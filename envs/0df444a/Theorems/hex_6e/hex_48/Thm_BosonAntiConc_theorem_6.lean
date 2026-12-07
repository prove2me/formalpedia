-- Prove2me | Theorems.hex_6e.hex_48.Thm_BosonAntiConc_theorem_6
-- name    : BosonAntiConc.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:46.540009+00:00
-- url     : https://prove2.me/theorems/6e48e4d3-8b7d-5833-ace8-debeacda2944
-- title:
--   Theorem 6 — closed form of the average outcome-collision probability $P_2(m,n)$ (corrected: ${}_2F_1$ summand $(a)_p/(b)_p$)
-- statement:
--   Let $m$ be the number of modes and $n\le m$ the number of photons, injected in the collision-free input $|S_{\mathrm{cf}}\rangle=|1,\dots,1,0,\dots,0\rangle$. Let $p_U(S)=|\langle S|\varphi_n(U)|S_{\mathrm{cf}}\rangle|^2$ be the probability of the output pattern $S\in\Phi_m^n$ for the interferometer $U$, and
--   $$P_2(m,n)=|\Phi_m^n|\sum_{S\in\Phi_m^n}\mathbb E_{U\sim U(m)}\big[p_U(S)^2\big]$$
--   the normalized average outcome-collision probability, with $U$ Haar-random. Then
--   $$P_2(m,n)=\sum_{k=0}^{n}\frac{(m+k-1)_k}{(m+n)_k}\;{}_2F_1(-k,\,n-k+1;\,2-m-2k;\,-1),$$
--   where $(x)_p=x(x+1)\cdots(x+p-1)$ is the Pochhammer symbol and
--   $${}_2F_1(-k,a;b;z)=\sum_{p=0}^{k}(-1)^p\binom{k}{p}\frac{(a)_p}{(b)_p}z^p .$$
--
--   For example $P_2(m,1)=2m/(m+1)$ and $P_2(m,0)=1$. This exact identity is the source of the integral form (Proposition 11), of the asymptotics in every regime of $m$ versus $n$ (Theorem 7) and of the anti-concentration bound (Corollary 1 (Appendix E)).
--
--   **Formalization Note** $P_2$ is defined from the Haar integral of the permanent-based output probabilities, not from the right-hand side; the Haar measure is the normalized Haar measure on `Matrix.unitaryGroup (Fin m) ℂ`. No denominator on the right vanishes: $(m+n)_k>0$, and $(2-m-2k)_p\ne0$ for $p\le k$ unless $m+k<2$, where $k=0$ and the product is empty.
--
--   Differences from the source:
--   - correction: (E31): ₂F₁(−k, a; b; z) = Σ_p (−1)^p C(k,p) (b)_p/(c)_p z^p → Σ_p (−1)^p C(k,p) (a)_p/(b)_p z^p; reason: typo: no c occurs in ₂F₁(−k, a; b; z), and the paper's own expansion (E82) uses (n−k+1)_j/(2−m−2k)_j, i.e. (a)_p/(b)_p
--   - correction: (E31) holds 'for any positive integer k' → ₂F₁ defined for every k ∈ ℕ, with value 1 at k = 0; reason: boundary convention: the sum (E30) starts at k = 0, where the terminating series has the single term p = 0
--   - correction: U_{S,T} takes s_i copies of the i-th row (Eq. (6)) → rows of U_{T,S} follow the output pattern T, columns the input pattern S; reason: notation: the stated orientation makes φ_n a homomorphism (φ_1(U) = U); P_2 is unchanged because the Haar measure is invariant under U ↦ Uᵀ
--   - reading: no range of (m, n) is stated → n ≤ m; reason: the collision-free input |1,…,1,0,…,0⟩ with n ones among m modes in (E33) exists only for n ≤ m
--   - generalization: m ≥ 1 modes (implicit) → every m ∈ ℕ, including m = 0; reason: at m = 0 only n = 0 is allowed and both sides equal 1; for m ≥ 1 the statement is the source's
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Section E 3, Theorem 6, pp. 47–48 (Eqs. (E30)–(E33))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

namespace BosonAntiConc

/-- **Theorem 6** (average outcome collision probability; arXiv:2604.14323v1, Theorem 6, pp. 47–48).
For `m` modes and `n ≤ m` photons, the normalized average outcome-collision probability
`P₂(m,n) = |Φ_m^n| Σ_{S ∈ Φ_m^n} E_{U∼Haar(U(m))}[p_U(S)²]` of a linear-optical circuit fed with the
collision-free input equals
`P₂(m,n) = Σ_{k=0}^n (m+k−1)_k/(m+n)_k · ₂F₁(−k, n−k+1; 2−m−2k; −1)`, with `(x)_p` the rising
Pochhammer symbol and `₂F₁(−k, a; b; z) = Σ_{p=0}^k (−1)^p C(k,p) (a)_p/(b)_p z^p`. -/
theorem theorem_6 (m n : ℕ) (hnm : n ≤ m) :
    P2 m n =
      ∑ k ∈ Finset.range (n + 1),
        poch ((m : ℝ) + k - 1) k / poch ((m : ℝ) + n) k *
          hyp2F1 k ((n : ℝ) - k + 1) (2 - (m : ℝ) - 2 * k) (-1) := by sorry

end BosonAntiConc
