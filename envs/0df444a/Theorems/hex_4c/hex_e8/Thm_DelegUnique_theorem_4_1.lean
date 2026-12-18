-- Prove2me | Theorems.hex_4c.hex_e8.Thm_DelegUnique_theorem_4_1
-- name    : DelegUnique.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:03.387643+00:00
-- url     : https://prove2.me/theorems/4ce8d307-e9e8-5f2c-810b-0c43cdff7068
-- title:
--   Theorem 4.1 — a game has a unique CCE that is pure iff it is strategically equivalent to an enforcement game
-- statement:
--   For every finite game $G$: there is a pure profile $a^*$ with $\mathrm{CCE}(G) = \{\delta_{a^*}\}$ if and only if $G$ is strategically equivalent to an enforcement game ($v_i(a_i, a_{-i}) = \gamma_i(u_i(a_i, a_{-i}) + \beta_i(a_{-i}))$, $\gamma_i > 0$). Moreover, if $G$ is strategically equivalent to an enforcement game with self-enforcing profile $a^*$, then $\mathrm{CCE}(G) = \{\delta_{a^*}\}$. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
--   - encoding: β_i : A_{-i} → ℝ → β i a function of (j : {j // j ≠ i}) → A j; reason: A_{-i} = ∏_{j≠i} A_j literally
--   - generalization: the equivalence → the equivalence and, in addition, that the unique pure CCE is the point mass at the enforcement game's self-enforcing profile; reason: the extra conjunct is what the proof of the 'if' direction (p. 38) shows; dropping it gives the printed theorem
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Theorem 4.1, p. 17; proof in Appendix B, pp. 38–39

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame

namespace DelegUnique

/-- **Theorem 4.1** (arXiv:2602.21470v1, p. 17; proof in Appendix B, pp. 38–39). A finite game `G`
has a unique CCE that is pure (`CCE(G) = {δ_{a*}}` for some pure profile `a*`) if and only if `G`
is strategically equivalent to an enforcement game. Moreover, in the "if" direction the unique CCE
is the point mass at the enforcement game's self-enforcing profile. -/
theorem theorem_4_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) :
    ((∃ aStar : ∀ i, A i, CCE u = {pureDist aStar}) ↔
        ∃ (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i),
          IsEnforcementGame v aStar ∧ StratEquiv u v) ∧
      ∀ (v : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i),
        IsEnforcementGame v aStar → StratEquiv u v → CCE u = {pureDist aStar} := by sorry

end DelegUnique
