-- Prove2me | Theorems.hex_ce.hex_fa.Thm_BNSNoisyChannel_generalized_ef_lemma
-- name    : BNSNoisyChannel.generalized_ef_lemma
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:43:59.440132+00:00
-- url     : https://prove2.me/theorems/cefad33e-f2c0-598a-b086-d90d2f520bbf
-- title:
--   Lemma (generalized entanglement fidelity lemma for operations), Eqs. (11.13) and (11.20)
-- statement:
--   Let $\mathcal E_m$ ($m$ in a finite set $M$) be quantum operations from $\mathbb C^a$ to $\mathbb C^b$ such that $\sum_m\mathcal E_m$ is trace-preserving, $\mathcal D_m$ trace-preserving operations from $\mathbb C^b$ to $\mathbb C^a$, $T=\sum_m\mathcal D_m\circ\mathcal E_m$ (11.14), and $\rho$ a density operator on $\mathbb C^a$, $d=\dim\mathbb C^a$. Then
--   $$S(\rho)\le\sum_m\operatorname{tr}(\mathcal E_m(\rho))\,I(\rho,\mathcal E_m)+2+4(1-F_e(\rho,T))\log_2d\qquad(11.13),$$
--   and also, as reached in the proof,
--   $$S(\rho)\le\sum_m\operatorname{tr}((\mathcal D_m\circ\mathcal E_m)(\rho))\,I(\rho,\mathcal D_m\circ\mathcal E_m)+2+4(1-F_e(\rho,T))\log_2d\qquad(11.20),$$
--   a term with zero trace counting as $0$.
--
--   Differences from the source:
--   - encoding: tr(E_m(rho)) I(rho, E_m) with tr E_m(rho) = 0 → the product with the zero trace, i.e. 0; reason: (7.3) is undefined there and the paper's sum gives such a term weight 0
--   - encoding: log d → Real.logb 2 (Fintype.card a); reason: the paper's logarithms are base 2 (p. 5) and d is the dimension of the system of rho
--   - generalization: E_m and D_m on a d-dimensional Q with Q′ also d-dimensional (convention, p. 3) → E_m from C^a to an arbitrary finite space C^b and D_m from C^b back to C^a; reason: the paper states (p. 14) that all its results go through for different input and output spaces; equal spaces are the paper's case, so the statement specializes to it
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Lemma (generalized entanglement fidelity lemma for operations), p. 21

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. XI A, Lemma (generalized entanglement fidelity lemma for operations), Eqs. (11.13)–(11.14),
p. 21: let `E_m` (`m ∈ M`, finite) be quantum operations with `Σ_m E_m` trace-preserving, `D_m`
trace-preserving operations, `ρ` a density operator on `ℂ^a` (`d = |a|`) and `T = Σ_m D_m ∘ E_m`. Then
`S(ρ) ≤ Σ_m tr(E_m(ρ)) I(ρ, E_m) + 2 + 4 (1 − F_e(ρ, T)) log₂ d` (11.13), and the form reached in the
proof, `S(ρ) ≤ Σ_m tr((D_m ∘ E_m)(ρ)) I(ρ, D_m ∘ E_m) + 2 + 4 (1 − F_e(ρ, T)) log₂ d` (11.20). A term
with zero trace counts as `0`. -/
theorem generalized_ef_lemma {a b M : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype M] (E : M → Op a b) (hE : ∀ m, IsQuantumOperation (E m))
    (hsum : IsChannel (∑ m, E m)) (D : M → Op b a) (hD : ∀ m, IsChannel (D m))
    (ρ : Matrix a a ℂ) (hρ : IsDensity ρ) :
    entropy ρ ≤ ∑ m, (E m ρ).trace.re * coherentInfo ρ (E m) + 2 +
        4 * (1 - entFidelity ρ (∑ m, D m ∘ E m)) * Real.logb 2 (Fintype.card a) ∧
    entropy ρ ≤ ∑ m, ((D m ∘ E m) ρ).trace.re * coherentInfo ρ (D m ∘ E m) + 2 +
        4 * (1 - entFidelity ρ (∑ m, D m ∘ E m)) * Real.logb 2 (Fintype.card a) := by sorry

end BNSNoisyChannel
