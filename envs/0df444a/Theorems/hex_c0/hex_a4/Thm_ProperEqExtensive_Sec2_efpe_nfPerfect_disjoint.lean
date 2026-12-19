-- Prove2me | Theorems.hex_c0.hex_a4.Thm_ProperEqExtensive_Sec2_efpe_nfPerfect_disjoint
-- name    : ProperEqExtensive.Sec2.efpe_nfPerfect_disjoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:47:43.915389+00:00
-- url     : https://prove2.me/theorems/c0a4e560-d038-5194-8e35-050ba994b51d
-- title:
--   Extensive-form perfect and normal-form perfect equilibria can be disjoint (Remark 2.6)
-- statement:
--   The sets of extensive-form perfect and normal-form perfect equilibria may be disjoint. This is the claim of Remark 2.6 of the source: "Surprisingly, the sets of extensive-form perfect and normal-form perfect equilibria may even be disjoint (Mertens 1995)."
--
--   **Claim.** There is a two-player extensive-form game $\Gamma$, given in sequence form, such that:
--
--   1. $\Gamma$ has an extensive-form perfect equilibrium (EFPE; Selten 1975, agent-form trembles);
--   2. $\Gamma$ has a normal-form perfect equilibrium point: $x_i=\mathbb E_{s\sim\pi_i}s$ for a perfect equilibrium $\pi$ (Definition 2.5) of the represented normal-form game, whose pure strategies are the pure sequence-form strategies;
--   3. no profile is both an EFPE and a normal-form perfect equilibrium point.
--
--   A witness game, of the type described in Mertens' first example (each player has a unique weakly dominant strategy, and the dominant-strategy equilibrium is not extensive-form perfect), is the following.
--
--   - Player 1 chooses $A$ or $B$, and after $A$ chooses $a$ or $b$.
--   - Player 2, observing nothing, chooses $e$ or $f$, and after $e$ chooses $c$ or $d$.
--   - Writing outcomes as (player-1 plan, player-2 plan) with payoffs $(u_1,u_2)$: $(Aa,f)=(1,1)$, $(Aa,ec)=(1,1)$, $(Aa,ed)=(1,0)$, $(Ab,ec)=(Ab,ed)=(0,\tfrac12)$, $(Ab,f)=(0,0)$, $(B,f)=(B,ec)=(1,0)$ and $(B,ed)=(0,0)$.
--
--   The plans $Aa$ and $ec$ are weakly dominant, so $(Aa,ec)$ is the unique normal-form perfect equilibrium point. In the agent form, keeping $A$ optimal against $B$ requires player 2's tremble to $ed$ to be at least player 1's own tremble $\beta$ to $b$. Keeping $e$ optimal against $f$ requires player 2's own later tremble to $d$ to be at most about $\beta/2$. These two requirements are incompatible.
--
--   **Formalization Note** The game is constructed explicitly in the proof, with both players' decision problems having sequences $\varnothing$, first-move action $1$, first-move action $2$, and the two continuations $3,4$ of action $1$. NF perfection of a point is expressed via `NFGame.IsPerfectEq` of `Γ.toVGame.toNF` and `VGame.expect`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Remark 2.6, p. 6 (PDF p. 8): 'Surprisingly, the sets of extensive-form perfect and normal-form perfect equilibria may even be disjoint Mertens [1995]'. Mertens 1995, Two examples of strategic equilibrium, GEB 8:378-388, first example (as described in its abstract).

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem efpe_nfPerfect_disjoint :
    ∃ Γ : EFG, (∃ x : Γ.Profile, Γ.IsExtPerfectEq x) ∧
      (∃ x : Γ.Profile, ∃ π : ∀ i, ↥(Γ.toVGame.V i) → ℝ,
          Γ.toVGame.toNF.IsPerfectEq π ∧ ∀ i, x i = Γ.toVGame.expect π i) ∧
      ∀ x : Γ.Profile, Γ.IsExtPerfectEq x →
        ¬ ∃ π : ∀ i, ↥(Γ.toVGame.V i) → ℝ,
          Γ.toVGame.toNF.IsPerfectEq π ∧ ∀ i, x i = Γ.toVGame.expect π i := by sorry

end ProperEqExtensive.Sec2
