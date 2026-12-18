-- Prove2me | Theorems.hex_4f.hex_31.Thm_MixedPB_least_mes_rate_le_of_group_funds
-- name    : MixedPB.least_mes_rate_le_of_group_funds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:53:32.378368+00:00
-- url     : https://prove2.me/theorems/4f31b856-220d-5e88-a16c-e65972ee4239
-- title:
--   A well-funded group caps the MES price of its project
-- statement:
--   **A well-funded group caps the MES price of its project.**
--
--   Fix an instance with voters $N=\{1,\dots,n\}$, a project $p$ with cost $c(p)$, supporter set $N_p$, and satisfaction weight $\mu(p)\ge0$. Fix also an MES state $s$ with remaining budgets $b_s(i)\ge0$.
--
--   Suppose a group $N'\subseteq N_p$ and a price $\tau\ge0$ satisfy
--
--   1. $b_s(i)\ge\tau\,\mu(p)$ for every $i\in N'$ (each member can still pay $\tau$ per unit of satisfaction), and
--   2. $c(p)\le|N'|\,\tau\,\mu(p)$ (together, at that price, the group covers the cost).
--
--   Then $p$ has a least MES rate $\sigma$ in state $s$, and
--
--   $$
--   \sigma\le\tau .
--   $$
--
--   This is the final step of the proof of Theorem 1 (and, analogously, of Theorems 2, 3 and 5). With cost satisfaction and $\tau=1/|N'|$, if every member of $N'$ still holds at least $c(p)/|N'|$, then $p$ is affordable at price $\rho(p)\le 1/|N'|$. So MES would have to select $p$ before any project of higher price.
--
--   **Formalization Note** Uses `MESState`, `IsLeastMESRate`, and `supporters` from `Definitions.Def_MixedPB_MES`. The proof invokes the platform lemma on the existence of least MES rates.
-- source:
--   arXiv:2606.23320v2, Section 4, proof of Theorem 1 (final step: p affordable with rho(p) <= 1/|N'|); reused in proofs of Theorems 2, 3, 5

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- A group `N' ⊆ N_p` whose members each still hold at least `τ μ(p)`, and who together can
cover `c(p)` at that per-member price (`c(p) ≤ |N'| τ μ(p)`), guarantees that `p` has a least
MES rate of at most `τ`. -/
theorem least_mes_rate_le_of_group_funds {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (hμ : 0 ≤ μ p)
    (hr : ∀ i, 0 ≤ s.remaining i) (N' : Finset (Fin n)) (hN' : N' ⊆ supporters I p)
    (τ : ℝ) (hτ : 0 ≤ τ) (hfund : ∀ i ∈ N', τ * μ p ≤ s.remaining i)
    (hcost : I.cost p ≤ (N'.card : ℝ) * (τ * μ p)) :
    ∃ σ, IsLeastMESRate I μ s p σ ∧ σ ≤ τ := by sorry

end MixedPB
