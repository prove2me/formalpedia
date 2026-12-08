-- Prove2me | Theorems.hex_85.hex_f2.Thm_SampMinEnt_theorem_6_4_prime
-- name    : SampMinEnt.theorem_6_4_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:12.421861+00:00
-- url     : https://prove2.me/theorems/85f2beae-ffb1-5d70-be19-2af9874b84dc
-- title:
--   Theorem 6.4′, p. 30 — $v_\rho(T_n)\ge H(X_{>0}|E)_{\rho/\sigma}-\frac nm\log|X|$
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. The value of the tree $T_n$ under the weighting $v_\rho$, i.e. the minimum over $\alpha^n\in[m]^n$ of $v_\rho(\alpha^n)=H(\emptyset|E)_{\rho^{\alpha^n}/\sigma}+\sum_{j=1}^nH(X_j|X_{>j}E)_{\rho^{\alpha^j}}$, satisfies $v_\rho(T_n)\ge H(X_{>0}|E)_{\rho/\sigma}-\frac nm\log|X|$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - reading: the weighting v_ρ 'specified by Figure 3' → the weighting of Figure 4 on the tree of Figure 3, v_ρ(α^n) = lhs of (45); reason: p. 29: 'for the weighting v_ρ specified by Figure 3, the weight v_ρ(α^n) coincides with the lhs of (45)'
--   - encoding: the tree T_n and its value → the minimum over α^n : Fin n → Fin m of the path weight; reason: p. 30 defines the value of a tree as the minimal path weight
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Theorem 6.4′, p. 30 (PDF 30)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers
import Definitions.hex_15.hex_25.Def_SampMinEnt_Blocks
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting
import Definitions.hex_03.hex_06.Def_SampMinEnt_SplitStates

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Theorem 6.4′, p. 30: "Let T_n be the tree introduced in Figure 3,
and let v_ρ be the weighting specified by Figure 3. Then v_ρ(T_n) ≥ H(X_{>0}|E)_{ρ/σ} −
(n/m) log|X|." p. 30: "we … define the value w(T) of a tree T with weighting w as the minimal value
of a path from the root to a leaf."
The weighting is `v_ρ` of Figure 4 (p. 29: "for the weighting v_ρ specified by Figure 3, the weight
v_ρ(α^n) coincides with the lhs of (45)"); `treeValue Ψ σ m univ` is `v_ρ(T_n)`.
-/

namespace SampMinEnt

/-- Theorem 6.4′: the value `v_ρ(T_n)` (minimal path weight) is at least
`H(X^n|E)_{ρ/σ} − (n/m) log|X|`. -/
theorem theorem_6_4_prime {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) :
    entXE Finset.univ (stateXE Ψ) σ - ((n / m * Real.logb 2 (Fintype.card X) : ℝ) : EReal) ≤
      treeValue Ψ σ m Finset.univ := by sorry

end SampMinEnt
