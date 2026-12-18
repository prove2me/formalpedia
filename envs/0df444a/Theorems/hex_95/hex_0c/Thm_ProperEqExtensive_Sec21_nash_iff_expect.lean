-- Prove2me | Theorems.hex_95.hex_0c.Thm_ProperEqExtensive_Sec21_nash_iff_expect
-- name    : ProperEqExtensive.Sec21.nash_iff_expect
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:08:23.742816+00:00
-- url     : https://prove2.me/theorems/950c5238-cd77-5a6e-8236-645dfd4c0a06
-- title:
--   Nash equilibrium of an extensive-form game depends only on the expected sequence-form point
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form with pure sequence-form strategy sets $S_i$ and multilinear utilities $U_i$. Let $\pi=(\pi_i)_i$ be a profile of mixed strategies $\pi_i\in\Delta(S_i)$, and let $\bar x_i=\mathbb E_{s\sim\pi_i}[s]$ be the expected sequence-form points. Then $\pi$ is a Nash equilibrium of the normal form of $\Gamma$ if and only if no player can gain by deviating from $\bar x$ to a pure sequence-form strategy:
--
--   $$\pi\ \text{is Nash}\iff U_i(s_i,\bar x_{-i})\le U_i(\bar x)\quad\text{for all } i \text{ and all } s_i\in S_i.$$
--
--   This is the remark in Section 2.1 of the paper that, for polytope games, whether $\lambda$ is a Nash equilibrium depends only on the point $\mathbb E_{s\sim\lambda}s\in X$. It is what allows equilibria of extensive-form games to be stated and computed in terms of sequence-form points.
--
--   **Formalization Note** The statement uses `NFGame.IsNash` for the represented normal-form game `Γ.toVGame.toNF`, with `VGame.expect` giving the expected points.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, p. 5 (PDF p. 7): 'whether λ_i is a Nash equilibrium depends only on the point E_{s∼λ} s ∈ X'.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive NFGame Classical

theorem nash_iff_expect (Γ : EFG) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ) (hπ : IsMixedProfile π) :
    Γ.toVGame.toNF.IsNash π ↔
      ∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
        Γ.U i (Function.update (fun j => Γ.toVGame.expect π j) i (a : Fin (Γ.T i).m → ℝ)) ≤
          Γ.U i (fun j => Γ.toVGame.expect π j) := by sorry

end ProperEqExtensive.Sec21
