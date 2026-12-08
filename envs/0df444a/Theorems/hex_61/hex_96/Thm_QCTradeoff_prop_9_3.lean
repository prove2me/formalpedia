-- Prove2me | Theorems.hex_61.hex_96.Thm_QCTradeoff_prop_9_3
-- name    : QCTradeoff.prop_9_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:27:58.130844+00:00
-- url     : https://prove2.me/theorems/61965173-2abb-53ff-8d7c-9a05ef496bc8
-- title:
--   Proposition 9.3 — an optimal covariant encoding with $|J|\le|G|(t+1)$ and at most $t+1$ orbits
-- statement:
--   Let the finite group $G$ act on the valid ensemble $E=\{\phi_i,p_i\}_{i\in I}$ as in Eq. (120), assume $p$ is $G$-invariant, and let the action partition $I$ into $t$ $G$-orbits. Then for every $R\ge0$ there exists a classical encoding $p(\cdot|\cdot):I\to J$ which is covariant for an action of $G$ on $J$ (Eq. (127)) and satisfies
--   $$|J|\le|G|(t+1),\qquad S(A:C)\le R,\qquad S(A:B|C)=M(E,R),$$
--   and $J$ consists of at most $t+1$ $G$-orbits.
--
--   Differences from the source:
--   - reading: "In fact, J partitions into t + 1 G-orbits" → at most t + 1 G-orbits; reason: the example after the proposition (p. 37) reads it as "at most t + 1 = 2 orbits", and |J| ≤ |G|(t + 1) only bounds the count from above
--   - reading: "for every R" → for every R ≥ 0; reason: for R < 0 no encoding has S(A : C) ≤ R
--   - generalization: "a projective unitary representation U_g" with (120) → unitaries U_g satisfying (120); reason: as in Theorem 9.1
--   - encoding: covariance q_{gj} = q_j, q(·|gj) = q(·|j)^g (Eq. (127)) → joint-law form P(gi, gj) = P(i, j) with P(i, j) = p_i p(j|i); reason: equivalent on every j with q_j > 0; the conditional is undefined at q_j = 0
--   - encoding: finite alphabet J of any size in M(E, R) → J = Fin k for every k; reason: every finite alphabet is in bijection with some Fin k
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Proposition 9.3, p. 36

import Mathlib
import Definitions.hex_63.hex_c1.Def_QCTradeoff_AVS
import Definitions.hex_52.hex_35.Def_QCTradeoff_Symmetry

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Proposition 9.3** (arXiv:quant-ph/0204038v1, p. 36). Let a finite group `G` act on the labels of
the valid ensemble `E` as in Eq. (120), with `p` `G`-invariant, and let the action have `t` orbits on
`ι`. Then for every `R ≥ 0` there is a classical encoding `p(·|·) : ι → J`, covariant for an action
of `G` on `J` (Eq. (127)), with `|J| ≤ |G|(t + 1)`, `J` made of at most `t + 1` orbits,
`S(A : C) ≤ R` and `S(A : B|C) = M(E, R)`. -/
theorem prop_9_3 {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (G : Type) [Group G]
    [Fintype G] [MulAction G ι] (E : Ensemble ι H) (hE : E.IsValid)
    (hG : IsGInvariantStates G E.ψ) (hp : ∀ g : G, translate E.p g = E.p) (R : ℝ) (hR : 0 ≤ R) :
    ∃ (k : ℕ) (act : MulAction G (Fin k)) (ch : ι → Fin k → ℝ), IsStochastic ch ∧
      k ≤ Fintype.card G * (numOrbits G ι + 1) ∧
      (letI := act; IsCovariantEnc G E.p ch ∧ numOrbits G (Fin k) ≤ numOrbits G ι + 1) ∧
      perfAC E ch ≤ R ∧ perfABgC E ch = Mfun E R := by sorry

end QCTradeoff
