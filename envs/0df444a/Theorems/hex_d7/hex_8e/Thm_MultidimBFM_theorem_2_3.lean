-- Prove2me | Theorems.hex_d7.hex_8e.Thm_MultidimBFM_theorem_2_3
-- name    : MultidimBFM.theorem_2_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:23:35.475794+00:00
-- url     : https://prove2.me/theorems/d78e3341-12c5-56af-ae98-b43e65b64572
-- title:
--   Theorem 2.3 — weighted VCG payments are truthful; the stated h_i gives IR and NPT (corrected: f : C → A)
-- statement:
--   (1) Let $A$ be a set of alternatives, $C_i$ classes of types $c_i:A\to\mathbb R_+$, $\alpha_i>0$, $\beta:A\to\mathbb R$, and $f(c)\in\arg\min_{a\in A}\big(\sum_i\alpha_ic_i(a)+\beta_a\big)$ for every $c\in C$. With payments $p_i(c)=-\frac1{\alpha_i}\big(\sum_{\ell\ne i}\alpha_\ell c_\ell(a^*)+\beta_{a^*}\big)+h_i(c_{-i})$, $a^*=f(c)$, where $h_i$ depends only on $c_{-i}$, the mechanism $(f,p)$ is truthful.
--
--   (2) For budget-feasible mechanism design ($A=2^U$, cost classes as in the model), the choice $h_i(c_{-i})=\frac1{\alpha_i}\min_{S\subseteq U-G_i}\big(\sum_{\ell\ne i}\alpha_\ell c_\ell(S)+\beta_S\big)$ makes the mechanism IR and NPT.
--
--   Differences from the source:
--   - correction: f : C → ℝ₊ → f : C → A; reason: typo: f(c) is defined as an argmin over a ∈ A and a* = f(c) is an alternative
--   - encoding: h_i depends only on c_{-i} → h i c = h i c′ whenever c and c′ agree off player i; reason: the same condition
--   - encoding: min_{S ⊆ U − G_i} → fmin over the powerset of univ \ G_i; reason: the family contains ∅, so fmin is the minimum
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 2.3 and the sentence after it, p. 13, PDF 14

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

namespace MultidimBFM

open Finset

/-- **Theorem 2.3** (VCG mechanism; Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible
Mechanism Design, arXiv:2508.09367v3, Theorem 2.3 and the sentence after it, p. 13, PDF 14).
Let `f(c) ∈ argmin_{a ∈ A} (Σ_i α_i c_i(a) + β_a)` for all `c ∈ C`, with `α_i > 0`. With payments
`p_i(c) = −(1/α_i)(Σ_{ℓ ≠ i} α_ℓ c_ℓ(a*) + β_{a*}) + h_i(c_{-i})`, `a* = f(c)`, where `h_i` depends
only on `c_{-i}`, the mechanism `(f, p)` is truthful. For budget-feasible mechanism design
(`A = 2^U`), `h_i(c_{-i}) := (1/α_i) min_{S ⊆ U − G_i} (Σ_{ℓ ≠ i} α_ℓ c_ℓ(S) + β_S)` ensures IR and
NPT.

**Formalization Note.** Part 1: alternatives form an arbitrary type `A`, types are
`c_i : A → ℝ₊` from public classes `C_i`; `h i c` depending only on `c_{-i}` is the hypothesis
that it is unchanged when only `c i` changes. Part 2: `A = 2^U` with the cost classes of the
budget-feasible setting (`c_ℓ(S) = c_ℓ(S ∩ G_ℓ)`), and the minimum over `S ⊆ U − G_i` is an
`fmin` over a family containing `∅`. The printed `f : C → ℝ₊` is a typo for `f : C → A`. -/
theorem theorem_2_3 {k : ℕ} {A : Type*} (C : Fin k → Set (A → ℝ))
    (hCnn : ∀ i, ∀ ci ∈ C i, ∀ a, 0 ≤ ci a) (α : Fin k → ℝ) (hα : ∀ i, 0 < α i) (β : A → ℝ)
    (f : (Fin k → A → ℝ) → A)
    (hf : ∀ c : Fin k → A → ℝ, (∀ i, c i ∈ C i) → ∀ a,
      ∑ i, α i * c i (f c) + β (f c) ≤ ∑ i, α i * c i a + β a)
    (h : Fin k → (Fin k → A → ℝ) → ℝ)
    (hh : ∀ i (c c' : Fin k → A → ℝ), (∀ j, j ≠ i → c j = c' j) → h i c = h i c') :
    (∀ c : Fin k → A → ℝ, (∀ i, c i ∈ C i) → ∀ i, ∀ ci' ∈ C i,
      (-(1 / α i) * (∑ ℓ ∈ univ.erase i, α ℓ * (Function.update c i ci') ℓ
            (f (Function.update c i ci')) + β (f (Function.update c i ci'))) +
          h i (Function.update c i ci')) - c i (f (Function.update c i ci')) ≤
        (-(1 / α i) * (∑ ℓ ∈ univ.erase i, α ℓ * c ℓ (f c) + β (f c)) + h i c) - c i (f c)) ∧
    (∀ {n m : ℕ} (owner : Fin n → Fin m) (CB : Fin m → Set (CostFn n)),
      IsCostClass owner CB → ∀ (αB : Fin m → ℝ), (∀ i, 0 < αB i) →
      ∀ (βB : Finset (Fin n) → ℝ) (fB : Profile n m → Finset (Fin n)),
      (∀ c, InClass CB c → ∀ S,
        ∑ i, αB i * c i (fB c) + βB (fB c) ≤ ∑ i, αB i * c i S + βB S) →
      let M : DetMech n m :=
        ⟨fB, fun c i => -(1 / αB i) * (∑ ℓ ∈ univ.erase i, αB ℓ * c ℓ (fB c) + βB (fB c)) +
          (1 / αB i) * fmin ((univ \ G owner i).powerset)
            (fun S => ∑ ℓ ∈ univ.erase i, αB ℓ * c ℓ S + βB S)⟩
      M.IsIR owner CB ∧ M.IsNPT owner CB) := by sorry

end MultidimBFM
