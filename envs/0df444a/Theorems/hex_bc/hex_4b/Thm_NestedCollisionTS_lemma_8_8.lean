-- Prove2me | Theorems.hex_bc.hex_4b.Thm_NestedCollisionTS_lemma_8_8
-- name    : NestedCollisionTS.lemma_8_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:45.962331+00:00
-- url     : https://prove2.me/theorems/bc4b2bd0-2f2e-54a4-9772-bc2305a739c8
-- title:
--   Lemma 8.8 — a bad structure is unlikely: Pr[BadStructure] ≤ ∑_{i=1}^ℓ O((2kT)^{ℓ+1}/(k_i^{2/i}N))^{k_i^{1/i}} (corrected: structure projector)
-- statement:
--   **Lemma 8.8** (arXiv:2602.23763v3, p. 47). Let $k_0=2kT$ and $k_1,\dots,k_\ell$ satisfy $T=\Omega(k_i)$ for every $i$. Then
--   $$\Pr\big[\mathsf{BadStructure}\in\mathrm{Expt}_{\mathsf{Structured}}(\Pi^{(k)}_{\mathsf{alter}},K,k_0,\dots,k_\ell)\big]\le\sum_{i=1}^\ell O\Big(\frac{(2kT)^{\ell+1}}{k_i^{2/i}N}\Big)^{k_i^{1/i}}.$$
--
--   Lean: $\ell\ge1$ and $c_T>0$ are fixed first, then $C$ and $N_*$, with $N=2^n\ge N_*$ and $T\ge c_Tk_i$. The algorithm $\mathcal A'$ makes at most $T$ queries and $T$ outputs (p. 38).
--
--   Differences from the source:
--   - correction: Π_structure = Π_{>k₀} ∏_{i=1}^ℓ Π^{i,*}_{>k_i} (Figure 9) → Π_structure = Π_{≤k₀} ∏_{i=1}^ℓ Π^{i,*}_{≤k_i}; reason: the text after Figure 9 (p. 45) defines GoodStructure as "no i ∈ {0,…,ℓ}, y with more than k_i i-tuples of sum y"; the printed product of the ">" projectors would make a good structure mean that every count is exceeded
--   - encoding: "T = Ω(k_i)" and the O of the bound → ∀ c_T, ∃ C N_*: T ≥ c_T k_i for i = 1..ℓ; the constant inside each power; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1)
--   - encoding: 𝒜' a unitary on XUWARD with PhO queries and Output operations (p. 38) → a list of unitaries on Q × A, PhO queries and Output operations, each reading x, u through a port into Q × A; Gen the Householder reflection mapping |0⟩ to the uniform superposition; reason: format of the registers; every quantity uses Gen only on |0⟩_S and through Gen† followed by Π_reset or a norm
--   - encoding: 2-outcome measurements (Π, I − Π) with Π = Π^{(k)}_alter, which is not a projector (Figures 6-9) → the experiments are sequences of branches ρ ↦ Π ρ Π†, ρ ↦ (I−Π) ρ (I−Π)†; Pr[R ⊆ Expt] is the total trace of the branches recording every result of R; reason: this is how the proofs (pp. 42-43) compute the probabilities
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Lemma 8.8, p. 47

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Lemma 8.8** (arXiv:2602.23763v3, p. 47). For `k₀ = 2kT` and `k₁, …, k_ℓ`, if `T = Ω(k_i)` for
every `k_i` then
`Pr[BadStructure ∈ Expt^{𝒜'}_{Structured}(Π^{(k)}_{alter}, K, k₀, k₁, …, k_ℓ)] ≤ ∑_{i=1}^ℓ O((2kT)^{ℓ+1} / (k_i^{2/i} N))^{k_i^{1/i}}`.

Reading: `ℓ ≥ 1` and `c_T > 0` fixed first; `C > 0` and `N_*` depend only on them; `N = 2^n ≥ N_*`;
`T ≥ c_T k_i` for `i = 1, …, ℓ`; `𝒜'` makes at most `T` queries and `T` `Output` operations
(Section 8 setup, p. 38); every round number `k`, threshold `K`, register `Q` and `{y_H}`. -/
theorem lemma_8_8 (l : ℕ) (hl : 1 ≤ l) (cT : ℝ) (hcT : 0 < cT) :
    ∃ C : ℝ, 0 < C ∧ ∃ Nstar : ℕ, ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (n M : ℕ) [NeZero M],
      Nstar ≤ 2 ^ n →
      ∀ (A' : AdvAlg Q M l n) (yH : DStd M n → Fin (2 ^ n)) (k K T : ℕ) (kk : ℕ → ℕ),
        A'.Bounded T → kk 0 = 2 * k * T → (∀ i ∈ Finset.Icc 1 l, cT * kk i ≤ T) →
        exptStructured A' (piAlter A' yH k) K kk [.badStructure] ≤
          ∑ i ∈ Finset.Icc 1 l,
            (C * (2 * (k : ℝ) * T) ^ (l + 1) / ((kk i : ℝ) ^ ((2 : ℝ) / i) * 2 ^ n)) ^
              ((kk i : ℝ) ^ ((1 : ℝ) / i)) := by sorry

end NestedCollisionTS
