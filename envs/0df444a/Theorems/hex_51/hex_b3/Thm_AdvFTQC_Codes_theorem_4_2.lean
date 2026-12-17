-- Prove2me | Theorems.hex_51.hex_b3.Thm_AdvFTQC_Codes_theorem_4_2
-- name    : AdvFTQC.Codes.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:26:39.63062+00:00
-- url     : https://prove2.me/theorems/51b345d0-eab8-5be6-bfd6-d0c977237f06
-- title:
--   Theorem 4.2 — explicit $A_i,E_i$ make every $C^I$ satisfy $d^I_X\ge\prod_{i\in I}(\ell_i-k_i+1)$ and $d^I_Z\ge\prod_{i\in I}(n_i-\ell_i+1)$
-- statement:
--   Let $u$ be a positive integer and, for $i\in[u]$, let $k_i<n_i$ be positive integers. Let $q_0\ge\max_in_i$ be a prime power, let $n'_i\ge n_i$ be integers, and let $F=\mathbb F_q$ be the finite field with $q=q_0^{\prod_{i\in[u]}n'_i}$ elements. Then there exist sets $A_i,E_i\subseteq\mathbb F_q$ with $|A_i|=k_i$ and $|E_i|=n_i$ for $i\in[u]$ with the following property. For every choice of integers $k_i\le\ell_i\le n_i$, every $\beta_i\in(\mathbb F_q^*)^{E_i}$ and every $I\subseteq[u]$, the polynomial evaluation subsystem product code $C^I=C^I(q,u,(\ell_i,A_i,E_i,\beta_i)_{i\in[u]})$ is well defined (its data satisfy the hypotheses of Definition 4.1), has X-distance
--   $$d^I_X\ge\prod_{i\in I}(\ell_i-k_i+1)\qquad(7)$$
--   and has Z-distance
--   $$d^I_Z\ge\prod_{i\in I}(n_i-\ell_i+1).\qquad(8)$$
--   The sets $A_i,E_i$ are chosen once, before $\ell_i$, $\beta_i$ and $I$.
--
--   Differences from the source:
--   - reading: "positive integers $u$, as well as $k_i<n_i$" → `0 < u`, `0 < k i` and `k i < n i`; reason: the positivity qualifier applies to the whole list, and the theorem asserts that $C^I$ is well defined at $\ell_i=k_i$, which by Definition 4.1 (positive integers $\ell_i$) requires $k_i\ge1$.
--   - reading: "explicit sets $A_i,E_i$" → existence of the sets; reason: explicitness is not a property of the sets that a statement can express; the explicit construction is given in the proof (p. 37: $E_i\subseteq\mathbb F_{q_0}$, $A_i\subseteq\alpha_i+\mathbb F_{q_{i-1}}$).
--   - reading: $C^I=C(q,|I|,(\ell_i,A_i,E_i,\beta_i)_{i\in I})$ for $I=\emptyset$, where Definition 4.1 asks for a positive number of factors → the empty subsystem product (one coordinate, $C_X=C_Z=F$); reason: the theorem quantifies over every $I\subseteq[u]$, and with the empty-product convention both bounds read $d\ge1$, which holds.
--   - encoding: $\mathbb F_q$ with $q=q_0^{\prod_in'_i}$ → a finite field `F` with `Fintype.card F = q₀ ^ ∏ i, n' i`, `IsPrimePow q₀`, and `∀ i, n i ≤ q₀` for $q_0\ge\max_in_i$; reason: $u\ge1$, so the maximum exists; same instances.
--   - encoding: $[u]$ → `Fin u`; $I\subseteq[u]$ → `I : Finset (Fin u)`; $C^I$ → the code of the data restricted to the subtype of `I`; "well defined" → `WellDefined` of the restricted data; reason: relabelling and Definition 4.1's hypotheses; same instances.
--   - encoding: $d^I_X$, $d^I_Z$ → `xDistance`, `zDistance` in `ℕ∞`; the natural-number differences $\ell_i-k_i$, $n_i-\ell_i$ do not truncate because $k_i\le\ell_i\le n_i$; reason: the paper's minima with $\min\emptyset=\infty$; same instances.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Theorem 4.2, p. 34

import Mathlib
import Definitions.hex_98.hex_2a.Def_AdvFTQC_Codes_CSSSubsystemCode
import Definitions.hex_2b.hex_5d.Def_AdvFTQC_Codes_PolyEvalProductCode

namespace AdvFTQC.Codes

/-- **Theorem 4.2** (arXiv:2608.16857v2, p. 34). Consider positive integers `u`, as well as
positive integers `kᵢ < nᵢ` for `i ∈ [u]`, and `q = q₀^{∏_{i ∈ [u]} n'ᵢ}` with `q₀ ≥ maxᵢ nᵢ` a
prime power and each `n'ᵢ ≥ nᵢ` an integer (`F` is a finite field with `q` elements). Then there
exist sets `Aᵢ, Eᵢ ⊆ F_q` with `|Aᵢ| = kᵢ`, `|Eᵢ| = nᵢ` for `i ∈ [u]` such that for every integer
`kᵢ ≤ ℓᵢ ≤ nᵢ`, every `βᵢ ∈ (F_q^*)^{Eᵢ}`, and every `I ⊆ [u]`, the polynomial evaluation subsystem
product code `C^I = C^I(q, u, (ℓᵢ, Aᵢ, Eᵢ, βᵢ)_{i ∈ [u]})` is well defined (its data satisfy the
hypotheses of Definition 4.1) and has X-distance `d^I_X ≥ ∏_{i ∈ I} (ℓᵢ − kᵢ + 1)` (7) and
Z-distance `d^I_Z ≥ ∏_{i ∈ I} (nᵢ − ℓᵢ + 1)` (8). -/
theorem theorem_4_2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (u : ℕ) (hu : 0 < u)
    (k n : Fin u → ℕ) (hk : ∀ i, 0 < k i) (hkn : ∀ i, k i < n i)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : ∀ i, n i ≤ q₀)
    (n' : Fin u → ℕ) (hn' : ∀ i, n i ≤ n' i)
    (hq : Fintype.card F = q₀ ^ ∏ i, n' i) :
    ∃ A E : Fin u → Finset F, (∀ i, (A i).card = k i ∧ (E i).card = n i) ∧
      ∀ ℓ : Fin u → ℕ, (∀ i, k i ≤ ℓ i ∧ ℓ i ≤ n i) →
      ∀ β : ∀ i, E i → F, (∀ i x, β i x ≠ 0) →
      ∀ I : Finset (Fin u),
        ((⟨ℓ, A, E, β⟩ : PolyEvalData F (Fin u)).restrict I).WellDefined ∧
        ((∏ i ∈ I, (ℓ i - k i + 1) : ℕ) : ℕ∞) ≤
          ((⟨ℓ, A, E, β⟩ : PolyEvalData F (Fin u)).restrict I).code.xDistance ∧
        ((∏ i ∈ I, (n i - ℓ i + 1) : ℕ) : ℕ∞) ≤
          ((⟨ℓ, A, E, β⟩ : PolyEvalData F (Fin u)).restrict I).code.zDistance := by sorry

end AdvFTQC.Codes
