-- Prove2me | Theorems.hex_d9.hex_97.Thm_OptCorrEqEFG_proposition_9
-- name    : OptCorrEqEFG.proposition_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:12.439322+00:00
-- url     : https://prove2.me/theorems/d997c87f-ca48-5f49-9348-b7e72ec50272
-- title:
--   Proposition 9 — NFCCE with E_μ(ω) ≥ λ exists iff some S with |S| ≤ |R^NFCCE| + 1 makes Sys(S) solvable
-- statement:
--   Given an extensive-form game with perfect recall, a linear objective $\omega$ and a threshold $\lambda$, there exists a correlation plan $\mu$ in NFCCE with $\mathbb E_\mu(\omega)\ge\lambda$ if and only if there exists $S\subseteq\Sigma$ with $|S|\le|\mathcal R^{\mathrm{NFCCE}}|+1$ such that $\mathrm{Sys}(S)$ — (C1(S)), (C2(S)), (C3(S, $\mathcal R^{\mathrm{NFCCE}}$)) and Equations (11), (17)–(20) — admits a real solution.
--
--   Differences from the source:
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - encoding: variables of Sys(S) indexed by the paper's index sets → real functions on all indices, unconstrained outside the paper's index sets; reason: unused variables occur in no constraint, so solvability is unchanged
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 9, p. 39

import Mathlib
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq
import Definitions.hex_9e.hex_e4.Def_OptCorrEqEFG_Sys

set_option autoImplicit false

namespace OptCorrEqEFG

open EFG

/-- **Proposition 9** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 9, p. 39). Given an extensive-form game with perfect recall, there
exists a correlation plan `μ` in NFCCE with `E_μ(ω) ≥ λ` if and only if there exists `S ⊆ Σ` with
`|S| ≤ |𝓡^NFCCE| + 1` such that `Sys(S)` admits a solution.

**Formalization Note.** The game is well-formed with perfect recall; `ω` is the linear objective
with rational coefficients `ω_i` and `λ` a rational threshold. `Sys(S)` is `SysNFCCE`: (C1(S)), (C2(S)), (C3(S, 𝓡^NFCCE)) and Equations (11), (17)–(20), solvable in real numbers. -/
theorem proposition_9 {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (∃ μ : G.Prof → ℝ, G.IsPlan μ ∧ G.IsNFCCE μ ∧ (lam : ℝ) ≤ G.expObj μ ω) ↔
      ∃ S : Finset G.Prof, S.card ≤ G.relNFCCE.card + 1 ∧ G.SysNFCCE ω lam S := by sorry

end OptCorrEqEFG
