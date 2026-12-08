-- Prove2me | Theorems.hex_8e.hex_e3.Thm_BipartiteQS_KeyBound_corollary_4_21
-- name    : BipartiteQS.KeyBound.corollary_4_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:02:45.928325+00:00
-- url     : https://prove2.me/theorems/8ee3f802-87c0-5f93-af06-1542789554db
-- title:
--   Corollary 4.21 — bound entangled states with $E_{sq}>0$ exist, and squashed entanglement is not a PPT monotone (corrected: $E_D$ as a supremum of rates, Table 3.1)
-- statement:
--   Both clauses hold:
--
--   1. There exist finite-dimensional $\mathcal H_A$, $\mathcal H_B$ and a bound entangled state $\rho_{AB}$ — a state that is not separable (Definition 3.1) and has zero distillable entanglement $E_D(\rho_{AB})=0$ (Table 3.1) — with $E_{sq}(\rho_{AB})>0$.
--   2. Squashed entanglement is not a PPT monotone: it does not have the property PPT Mon of Table 3.2, i.e. there are a PPT operation $\rho\mapsto\{p_j,\rho_j\}$ (§3.2.2, p. 102: a finite instrument with completely positive branches, trace preserving in total, transforming PPT states into PPT states) and a state $\rho$ with $\sum_jp_jE_{sq}(\rho_j)>E_{sq}(\rho)$.
--
--   $E_{sq}$ is the squashed entanglement of Definition 4.1 (bits, extensions of any finite dimension), $E_D(\rho)=\lim_{\epsilon\to0}\limsup_n\sup\{m/n:\exists\Lambda\in\mathrm{LOCC},\ \delta(\Phi^{+\otimes m},\Lambda(\rho^{\otimes n}))\le\epsilon\}$.
--
--   **Formalization Note** Definitions are in `BipartiteQS.KeyBound.Basic` on the published `AntisymEnt` library. Clause 1 is an existential over local index types in `Type` with their `Fintype`/`DecidableEq` instances. $E_{sq}$ is `AntisymEnt.squashedEnt`, valued in $[0,\infty]$.
--
--   Differences from the source:
--   - correction: Table 3.1 prints E_D = lim_{ε→0} inf_Λ {m/n | δ(P_{ψ⁻}^{⊗n}, Λ(ρ^{⊗m})) ≤ ε} → E_D = inf_{ε>0} limsup_n sup {m/n : δ(Φ⁺^{⊗m}, Λ(ρ^{⊗n})) ≤ ε}, m pairs from n copies; reason: as printed, m counts copies of ρ and n singlets (swapped relative to the K_D and E_C rows of the same table), so the infimum is copies consumed per singlet, the reciprocal of a distillation rate, under which "E_D = 0" cannot mean that no Bell states can be extracted (p. 88); the thesis's own key rate (Definition 3.6, p. 98, "sup", "asymptotic ratio") and [BDSW96] maximise m/n pairs per copy
--   - reading: lim over the number of copies → limsup (E_D⁺); reason: the larger value, so E_D⁺ = 0 is the stronger requirement and clause 1 is the strongest form
--   - reading: "bound entangled states, i.e. states from which no Bell states can be extracted but which nevertheless require Bell states for their construction" (p. 88) → a state that is not separable with E_D = 0; reason: "require Bell states for their construction" is entanglement (Definition 3.1) and "no Bell states can be extracted" is zero distillation rate, as in the chunk brief
--   - reading: "PPT operation is a quantum operation that transform[s] states whose partial transpose is a positive operator (PPT states) into other PPT states" (p. 102) → a finite Kraus instrument, trace preserving in total, each branch mapping every PPT state to an operator with positive semidefinite partial transpose; reason: PPT Mon (Table 3.2) is stated for operations ρ → {p_i, ρ_i}, and ρ_i = Λ_i(ρ)/p_i is PPT exactly when Λ_i(ρ)^Γ ≥ 0
--   - encoding: the singlet P_{ψ⁻} → the ebit Φ⁺; reason: they differ by a local unitary, which is LOCC, so the rates agree
--   - encoding: separable = convex combination of pure product states (Definition 3.1) → convex hull of product states ρ_A ⊗ ρ_B (published sepStates); reason: every product state is a convex combination of pure product states; the same set
--   - encoding: E_sq and E_D real → values in [0, ∞], weights p_j through ENNReal.ofReal, an outcome with p_j = 0 contributing 0; reason: both quantities are nonnegative; the same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 4.21, p. 143

import Mathlib
import Definitions.hex_87.hex_d0.Def_BipartiteQS_KeyBound_Basic

open scoped ENNReal

namespace BipartiteQS.KeyBound

/-- **Corollary 4.21** (Christandl, *The Structure of Bipartite Quantum States*, PhD thesis,
2006, arXiv:quant-ph/0604183v1, p. 143, PDF 170): "There exist bound entangled states `ρ_AB`
with `E_sq(ρ_AB) > 0`. In particular, squashed entanglement is not a PPT monotone."

Both clauses: (1) for some finite local dimensions there is a state `ρ` that is entangled
(not separable, Definition 3.1), has zero distillable entanglement (`E_D(ρ) = 0`, Table 3.1) and
has strictly positive squashed entanglement; (2) squashed entanglement does not have the property
PPT Mon of Table 3.2 (monotonicity on average under PPT operations, §3.2.2). -/
theorem corollary_4_21 :
    (∃ (α β : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Fintype β) (_ : DecidableEq β)
        (ρ : Matrix (α × β) (α × β) ℂ),
        IsBoundEntangled ρ ∧ 0 < AntisymEnt.squashedEnt ρ) ∧
      ¬ IsPPTMonotone squashedMeasure := by sorry

end BipartiteQS.KeyBound
