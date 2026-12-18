-- Prove2me | Theorems.hex_b1.hex_2a.Thm_KDistinctLB_lemma_6_14
-- name    : KDistinctLB.lemma_6_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:41.105977+00:00
-- url     : https://prove2.me/theorems/b12a0d7f-b30d-5665-bd8a-bc984dc9fcea
-- title:
--   Lemma 6.14 — $\|\Xi\Upsilon^+_\ell\psi'_t\|=O(1/\sqrt n)$ for $\ell=2,\dots,k-1$
-- statement:
--   Fix $k\ge2$ and $c_0>0$. There is $C$ such that for the collections $M_\ell$ of Section 6.1, every $\ell\in\{2,\dots,k-1\}$, every algorithm and every $t$,
--   $$\|\Xi\Upsilon^+_\ell\psi'_t\|\le\frac C{\sqrt n} .$$
--
--   Differences from the source:
--   - encoding: the algorithm U_T O_x U_{T-1} ⋯ O_x U_0 applied to |0⟩_A, followed by an orthogonal measurement {Π_ρ} → QueryAlg: unitaries U_t (only U_0,…,U_T are used by a T-query algorithm), an initial unit vector of A, and an orthogonal measurement summing to the identity; reason: U_0 is an arbitrary unitary, so allowing any initial unit vector gives the same set of algorithms; the orthogonal measurement is the paper's own normalisation (p. 11)
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - reading: μ_k contains exactly one k-block, all other blocks are smaller, and Ω(n) ℓ-blocks for all ℓ ∈ [k−1] → IsKDistBase k c₀ h: the highlighted block of h is a k-block, every other block has size < k, and there are at least c₀ n blocks of size ℓ for every ℓ ∈ [k−1]; reason: Ω(n) read as an explicit constant c₀ > 0 quantified before n
--   - encoding: M_k: the orbit of μ_k with L⁺_μ the supersets of its only k-block → the orbit of the highlighted partition (μ_k, k-block) with L⁺_μ the supersets of the highlighted block; reason: p. 35: for M_k there is no difference between the highlighted and unhighlighted versions
--   - encoding: μ_ℓ obtained from μ_{ℓ+1} by splitting off one element of its highlighted block → hier: split off the largest element of the highlighted block at each step; reason: the orbit M_ℓ does not depend on which element is split off
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 42, Lemma 6.14

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

universe u v w

namespace KDistinctLB

/-- **Lemma 6.14** (arXiv:2604.05133v2, p. 42). For `k ≥ 2` and `c₀ > 0` there is `C` such that,
for the collections `M_ℓ` of Section 6.1, every `ℓ = 2, …, k−1`, every algorithm and every `t`:
`‖ΞΥ⁺_ℓψ'_t‖ ≤ C/√n`. -/
theorem lemma_6_14 :
    ∀ (k : ℕ), 2 ≤ k → ∀ c₀ : ℝ, 0 < c₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], ∀ (h : HPart n), IsKDistBase k c₀ h →
      ∀ ℓ, 2 ≤ ℓ → ℓ ≤ k - 1 →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (R : Type v) [Fintype R]
        (A : QueryAlg n q W R) (t : ℕ),
        ‖app (Xi (q := q) (Mcoll h k ℓ) W)
            (app (liftA ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ))))
              (A.psi' t))‖ ≤ C / Real.sqrt n := by sorry

end KDistinctLB
