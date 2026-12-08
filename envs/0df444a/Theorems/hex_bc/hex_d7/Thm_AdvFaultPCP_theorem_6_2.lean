-- Prove2me | Theorems.hex_bc.hex_d7.Thm_AdvFaultPCP_theorem_6_2
-- name    : AdvFaultPCP.theorem_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:20.640061+00:00
-- url     : https://prove2.me/theorems/bcd7e8b9-fd4a-5c81-9fc5-001a0e88cd6a
-- title:
--   Theorem 6.2: PCPs for circuit-satisfiability with inverse-polylogarithmic soundness
-- statement:
--   PCPs for circuit-satisfiability with inverse-polylogarithmic soundness (Theorem 1.4, p. 9, restates it informally). Fix a set $\mathcal G$ of gates over $\mathbb F_2$, each acting on $O(1)$ bits. There is $C>0$ such that for every $\epsilon>0$ there are $s_0(\epsilon)>0$, constants $\ell,c_1,c_2>0$ and a polynomial-time algorithm that takes a circuit $\mathcal R$ using $\mathcal G$ of size $s\ge s_0(\epsilon)$ with a single output dit and outputs a CSP instance $\mathcal P$ with $n\le s^{1+\epsilon}$ variables, $m=\Theta(n)$ constraints ($c_1n\le m\le c_2n$) and locality $O(1)$ ($\le\ell$), such that (1) (completeness) if some input $x$ has $\mathcal R(x)=0$ then $\mathcal P$ is satisfiable; (2) (soundness) if every input has $\mathcal R(x)=1$ then $\mathcal P$ has no $1/(\log_2m)^{C\max(1,1/\epsilon)}$-approximate solution.
--
--   Differences from the source:
--   - reading: no 1/(log m)^{O(1/ε)}-approximate solution → no 1/(log₂ m)^{C·max(1, 1/ε)}-approximate solution, C fixed before ε; reason: O(1/ε) is an asymptotic bound for small ε: the proof applies Theorem 5.1 with ε′ = ε/16 < 1/8 and its own bounds ((63), p. 69: m ≤ M·(log|N̄|)^{O(1/ε)}, with the space factor (log|N̄|)²) give exponents of the form C(1 + 1/ε); for fixed ε, s₀(ε) absorbs the constants, so C·max(1, 1/ε) is the paper's O(1/ε) (equal to C/ε for ε ≤ 1); not a refutation of the printed statement
--   - reading: O(1), Θ(n), s₀(ε), the O(1/ε) exponent → explicit constants: C before ε; s₀, ℓ, c₁, c₂ after ε; reason: the paper fixes ε and G before s₀; C before ε keeps O(1/ε) meaningful
--   - reading: "polynomial-time algorithm" → Turing.TM2ComputableInPolyTime from the encoding of R to the encoding of P; reason: polynomial in the input length
--   - encoding: a set G of gates each acting on O(1) bits; identity gates → gate : ι → Gate F₂ with ι finite; descriptions with labels Option ι, none the identity gate, not counted in the size; reason: a set of gates of bounded arity over F₂ is finite; identity gates are always allowed
--   - encoding: CSP instance (Definition 6.1); "has a single output dit"; R(x) = 0 → CSP with constraint lists and predicates, conclusion includes CSP.WF (variables in [n], no repeats); |act T| = 1; every output dit has value 0; reason: Definition 6.1's B_j ⊆ [n]
--   - encoding: log → Real.logb 2; reason: logarithms are base 2 (Section 5.2, p. 55)
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Theorem 6.2, p. 67

import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_58.hex_af.Def_AdvFaultPCP_Syntax

set_option autoImplicit false

namespace AdvFaultPCP

/-- Theorem 6.2 (PCPs for circuit-satisfiability with inverse-polylogarithmic soundness;
arXiv:2608.16860v1, p. 67). Fix a set `G` of gates each acting on `O(1)` bits (a finite gate set
`gate : ι → Gate F_2`; identity gates, label `none`, are always allowed and not counted in the
size). There is `C > 0` such that for every `ε > 0` there are `s₀(ε) > 0`, constants `ℓ, c₁, c₂ > 0`
and a polynomial-time algorithm that takes a circuit `R` using `G` of size `s ≥ s₀(ε)` with a single
output dit and outputs a CSP instance `P` with `n ≤ s^{1+ε}` variables, `m = Θ(n)` constraints
(`c₁ n ≤ m ≤ c₂ n`) and locality `O(1)` (`≤ ℓ`), such that
1. (completeness) if some input `x` has `R(x) = 0`, then `P` is satisfiable;
2. (soundness) if every input `x` has `R(x) = 1`, then `P` has no
   `1/(log m)^{O(1/ε)}`-approximate solution, the exponent `O(1/ε)` being `C · max(1, 1/ε)`.
"Polynomial time" is polynomial in the length of the encoding of `R`; logarithms are base 2. -/
theorem theorem_6_2 (ι : Type) [Fintype ι] (gate : ι → Gate (ZMod 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ s0 : ℕ, 0 < s0 ∧ ∃ (ℓ : ℕ) (c1 c2 : ℝ), 0 < ℓ ∧ 0 < c1 ∧ 0 < c2 ∧
    ∃ f : GCirc (Option ι) → CSP,
      Nonempty (Turing.TM2ComputableInPolyTime (encGCirc (finCode (Option ι))) encCSP f) ∧
      ∀ R : GCirc (Option ι), R.WF (optGate gate) →
        ((R.toCircuit (optGate gate)).act R.T).card = 1 →
        s0 ≤ R.size (optGate gate) →
        (f R).WF ∧
        ((f R).nvars : ℝ) ≤ (R.size (optGate gate) : ℝ) ^ (1 + ε) ∧
        c1 * ((f R).nvars : ℝ) ≤ (f R).m ∧ ((f R).m : ℝ) ≤ c2 * ((f R).nvars : ℝ) ∧
        (f R).Locality ℓ ∧
        ((∃ x, (R.toCircuit (optGate gate)).OutputsConst x 0) → (f R).Satisfiable) ∧
        ((∀ x, (R.toCircuit (optGate gate)).OutputsConst x 1) →
          ∀ y, ¬ (f R).IsApprox (1 / Real.logb 2 (f R).m ^ (C * max 1 (1 / ε))) y) := by sorry

end AdvFaultPCP
