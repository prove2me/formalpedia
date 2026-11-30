-- Prove2me | Theorems.hex_8e.hex_f5.Thm_CyclicForrelation_Even_biased_test_bound
-- name    : CyclicForrelation.Even.biased_test_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:55.034598+00:00
-- url     : https://prove2.me/theorems/8ef54479-7273-5b4e-8c6e-3c8399977216
-- title:
--   Test success $\le \tfrac12+2\varepsilon\sqrt{M_t}$ for fixed shifts
-- statement:
--   Fix $m\ge2$, $0\le4\varepsilon\le1$, a query list $L$, shifts $t\in G^{m-1}$ and a test $\varphi$ mapping answer lists to a guess of the hidden sign. Draw the masks $A$ uniformly, a uniform sign $\sigma$, and independent final signs $B(y)$ with $\Pr[B(y)=b\mid\sigma]=\frac{1+4\varepsilon\sigma b}2$; the instance is Construction 2 with final oracle $F(y)=B(y)\prod_jA_j(y+t_j)$. Let $y$ be **a queried collision location** for shifts $t$ when $(2m-1,y)\in L$ and $(2j+1,\,y+t_j)\in L$ for every $0\le j<m-1$ (zero-based oracle indices: the mask $A_j$ sits at position $2j+1$, the final oracle at position $2m-1$). Let $M_t$ be the number of queried collision locations. Then
--   $$\Pr\big[\varphi(\text{answers on }L)=\sigma\big]\le\frac12+2\varepsilon\sqrt{M_t}.$$
--
--   This is the fixed-shift version of the total-variation bound (16) combined with the fact that a test between two equally likely hypotheses succeeds with probability at most $(1+\mathrm{TV})/2$.
--
--   **Formalization Note** The statement is unnormalized: the left side is the sum over $A$, $B$, $\sigma$ of the $B$-weight times the success indicator, and the right side is $(1+4\varepsilon\sqrt{M_t})$ times the number of mask tuples.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 12, Eq. (16) and the testing argument before Eq. (17), for fixed shifts and queries.

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even

/-- Eq. (16) for fixed shifts and fixed queries: averaged over uniform masks A, the biased final
signs B (bias 4εσ) and a uniform hidden sign σ, any test φ of the answers on L guesses σ with
probability at most 1/2 + 2ε√M, where M is the number of queried collision locations.
(Unnormalized: the left side sums over A, B, σ; the right side multiplies by the number of A.) -/
theorem biased_test_bound (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 ≤ ε) (hε4 : 4 * ε ≤ 1)
    (L : List (Fin (2 * m) × Cube n)) (t : Fin (m - 1) → Cube n) (φ : List Bool → Bool) :
    ∑ A : Fin (m - 1) → Cube n → Bool, ∑ B : Cube n → Bool, ∑ σ : Bool,
      (∏ y, (1 + 4 * ε * signValue σ * signValue (B y)) / 2) *
        (if φ (L.map (fun p => plantedTuple t A B p.1 p.2)) = σ then 1 else 0) ≤
      (1 + 4 * ε * Real.sqrt ((((Finset.univ.filter (fun y : Cube n =>
        (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
        ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ))) *
        (Fintype.card (Fin (m - 1) → Cube n → Bool) : ℝ) := by sorry

end CyclicForrelation.Even
