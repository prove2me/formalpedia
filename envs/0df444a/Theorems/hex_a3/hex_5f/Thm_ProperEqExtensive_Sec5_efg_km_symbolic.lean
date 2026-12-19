-- Prove2me | Theorems.hex_a3.hex_5f.Thm_ProperEqExtensive_Sec5_efg_km_symbolic
-- name    : ProperEqExtensive.Sec5.efg_km_symbolic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:29:20.136831+00:00
-- url     : https://prove2.me/theorems/a35f082c-1f20-56e2-971d-43b1a230493d
-- title:
--   Symbolic KM proper equilibria in extensive-form potential games
-- statement:
--   Extensive-form potential games, the class of Theorem 5.7(3), admit a symbolic Kohlberg–Mertens (KM) proper equilibrium over pure plans, whose limit is a pure normal-form proper equilibrium.
--
--   Let $\Gamma$ be an extensive-form game in sequence form that is an exact potential game: some $\Phi$ on profiles of pure plans satisfies $u_i(a,s_{-i})-u_i(s)=\Phi(a,s_{-i})-\Phi(s)$. Let $V_i$ be player $i$'s finite set of pure plans (vertices of her sequence-form polytope).
--
--   **Claim.** There are rankings $r_i:V_i\to\{0,\dots,|V_i|-1\}$ and $\epsilon_0>0$ such that:
--
--   1. for every $0<\epsilon<\epsilon_0$, the profile of geometric perturbations $\pi_i(\epsilon)(a)\propto\epsilon^{r_i(a)}$ is an $\epsilon$-proper equilibrium of the induced normal-form game; and
--   2. the profile $s$ of top-ranked pure plans ($r_i(s_i)=0$) is a normal-form proper equilibrium point of $\Gamma$.
--
--   This places the potential-game case of Theorem 5.7 within the symbolic local-search framework. A single combinatorial certificate (one ranking per player) witnesses $\epsilon$-properness uniformly for small $\epsilon$. Over pure plans, however, such rankings have exponential size, which is why the extensive-form PLS clause needs a sequence-form version.
--
--   **Formalization Note** The induced normal-form game is `Γ.toVGame.toNF`, whose strategies are the pure plans `Γ.toVGame.V i`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) and its proof (PDF p. 17-18), via the framework of Anagnostides et al. (2025); Definitions 2.4 and 2.5.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive Classical

theorem efg_km_symbolic (Γ : EFG) (hpot : Γ.IsPotential) :
    ∃ (r : ∀ i, ↥(Γ.toVGame.V i) ≃ Fin (Fintype.card ↥(Γ.toVGame.V i))) (ε₀ : ℝ), 0 < ε₀ ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → Γ.toVGame.toNF.IsEpsProperEq ε
        (fun j (a : ↥(Γ.toVGame.V j)) => ε ^ (r j a : ℕ) /
          ∑ k : Fin (Fintype.card ↥(Γ.toVGame.V j)), ε ^ (k : ℕ))) ∧
      ∃ s : ∀ i, ↥(Γ.toVGame.V i), (∀ i, (r i (s i) : ℕ) = 0) ∧
        Γ.IsNFProperEqPoint (fun i => (s i : Fin (Γ.T i).m → ℝ)) := by sorry

end ProperEqExtensive.Sec5
