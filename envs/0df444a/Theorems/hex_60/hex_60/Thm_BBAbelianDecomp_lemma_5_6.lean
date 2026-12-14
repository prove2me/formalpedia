-- Prove2me | Theorems.hex_60.hex_60.Thm_BBAbelianDecomp_lemma_5_6
-- name    : BBAbelianDecomp.lemma_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:05.027748+00:00
-- url     : https://prove2.me/theorems/6060a899-0488-5af1-95fd-2aa0eab27fe5
-- title:
--   Lemma 5.6 — the congruences (45) have exactly $[H^+:A]$ solutions, the extensions of $\psi$
-- statement:
--   Let $H^+=\bigoplus_{i=1}^s\langle y'_i\rangle$ with $\mathrm{ord}(y'_i)=M_i$, let $a_j=\sum_i\alpha_{j,i}y'_i$ for $1\le j\le d$, and set $A=\langle a_1,\dots,a_d\rangle$. For an exact lattice phase $v=(p,q)\in L^*/\mathbb Z^m$, let $\psi=\chi_v|_A$. The congruence system
--   $$\sum_{i=1}^s\alpha_{j,i}\frac{\xi_i}{M_i}\equiv p_j-\sum_{l=1}^b\beta_{j,l}q_l\pmod1,\qquad1\le j\le d,\tag{45}$$
--   has exactly $[H^+:A]=|H^+|/|A|$ solutions $\xi\in\prod_i\mathbb Z_{M_i}$. Under the identification $\widehat{H^+}\cong\prod_i\mathbb Z_{M_i}$, these solutions are exactly the characters of $H^+$ whose restriction to $A$ is $\psi$. Hence the system always has a solution, and the solution is unique if and only if $A=H^+$.
--
--   The lemma recovers the character values on the large-order generators $y'_i$.
--
--   Differences from the source:
--   - generalization: the Section 5.1 setup: coefficients α_{j,i}, β_{j,l} ∈ [0, 2^{2n}) and the threshold N_i ≤ B < M_i → arbitrary integer coefficients and arbitrary valid decompositions H_k = H^− ⊕ H^+ (no threshold); reason: the lemma does not use the range of the coefficients or the threshold; the source setup is a special case
--   - encoding: exactly [H^+ : A] = |H^+|/|A| solutions → (number of solutions)·|A| = |H^+|; reason: the same equality without division
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Lemma 5.6, p. 43 (PDF 43)

import Mathlib
import Definitions.hex_30.hex_d1.Def_BBAbelianDecomp_Extension

namespace BBAbelianDecomp

/-- arXiv:2609.36480v2, Lemma 5.6, p. 43 (PDF 43). Let `H^+ = ⊕_i ⟨y′_i⟩` with `ord(y′_i) = M_i`,
`a_j = Σ_i α_{j,i} y′_i`, `A = ⟨a_1, …, a_d⟩`, and let `v = (p, q) ∈ L*/ℤ^m` be an exact lattice phase
with `ψ = χ_v|_A`. The congruence system (45) has exactly `[H^+ : A] = |H^+|/|A|` solutions
`ξ ∈ ∏ ℤ/M_i`; these are precisely the labels of the characters of `H^+` whose restriction to `A` is
`ψ`; hence a solution always exists, and it is unique iff `A = H^+`. -/
theorem lemma_5_6 (G : Type*) [AddCommGroup G] [Finite G] (S : ExtSetup G) (hS : S.Valid)
    (v : S.Idx → UnitAddCircle) (hv : v ∈ dualClasses S.L) :
    {ξ : S.CycPlus | S.Cong v ξ}.ncard * Nat.card S.Asub = Nat.card S.Hplus ∧
      (∀ ξ : S.CycPlus, S.Cong v ξ ↔ ∀ g ∈ S.Asub, S.charXi ξ g = S.chiV v g) ∧
      (∃ ξ : S.CycPlus, S.Cong v ξ) ∧
      ((∃! ξ : S.CycPlus, S.Cong v ξ) ↔ S.Asub = S.Hplus) := by sorry

end BBAbelianDecomp
