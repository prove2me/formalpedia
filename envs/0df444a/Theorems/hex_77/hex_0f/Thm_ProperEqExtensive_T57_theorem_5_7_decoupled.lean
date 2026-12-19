-- Prove2me | Theorems.hex_77.hex_0f.Thm_ProperEqExtensive_T57_theorem_5_7_decoupled
-- name    : ProperEqExtensive.T57.theorem_5_7_decoupled
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:52:36.199523+00:00
-- url     : https://prove2.me/theorems/770f2543-a2f8-54d0-8a9f-2c39101115b2
-- title:
--   Theorem 5.7 for decoupled games
-- statement:
--   Theorem 5.7 of the source places normal-form proper equilibrium computation in FIXP$_a$ (general games), PPAD (polymatrix), PLS (potential) and CLS (polymatrix potential). This theorem proves all four memberships for the class of **decoupled** extensive-form games.
--
--   A game $\Gamma$ is *decoupled* if every player's utility vector $u_i(x_{-i})\in\mathbb R^{\Sigma_i}$ does not depend on the profile: $u_i(x)=u_i(y)$ for all players $i$ and all profiles $x,y$.
--
--   **Claim.** Restricted to decoupled games:
--
--   1. computing a $\delta$-near normal-form proper equilibrium is in FIXP$_a$;
--   2. computing an exact normal-form proper equilibrium is in PPAD;
--   3. computing a $\delta$-near normal-form proper equilibrium is in PLS; and
--   4. computing a $\delta$-near normal-form proper equilibrium is in CLS.
--
--   Each problem is total and polynomial-time reduces to the canonical complete problem of the class. Decoupled games are potential games, and they include one-player games. The theorem therefore extends `ProperEqExtensive.T57.theorem_5_7_one_player` and covers instances of clauses (3) and (4) of Theorem 5.7.
--
--   **Formalization Note** The classes are as in `Def_ProperEqExtensive_Circuit` (FIXP$_a$, PPAD, LocalOpt, Continuous-LocalOpt; no efficient verification, as in Remark 2.9).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7 (PDF p. 15).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem theorem_5_7_decoupled :
    InFIXPa (nearPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) ∧
    InPPAD (exactPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) ∧
    InPLS (nearPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) ∧
    InCLS (nearPEProblem fun Γ : EFG => ∀ i (x y : Γ.Profile), Γ.uvec i x = Γ.uvec i y) := by sorry

end ProperEqExtensive.T57
