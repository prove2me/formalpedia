-- Prove2me | Theorems.hex_77.hex_9b.Thm_OptCorrEqEFG_proposition_7
-- name    : OptCorrEqEFG.proposition_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:55.688475+00:00
-- url     : https://prove2.me/theorems/779bb7e9-bcf9-561c-b246-c9c7ef64b060
-- title:
--   Proposition 7 — EFCE with E_μ(ω) ≥ λ exists iff some S with |S| ≤ |R^EFCE| + 1 makes Sys(S) solvable
-- statement:
--   Given an extensive-form game with perfect recall, a linear objective $\omega$ and a threshold $\lambda$, there exists a correlation plan $\mu$ in EFCE with $\mathbb E_\mu(\omega)\ge\lambda$ if and only if there exists $S\subseteq\Sigma$ with $|S|\le|\mathcal R^{\mathrm{EFCE}}|+1$ such that $\mathrm{Sys}(S)$ — (C1(S)), (C2(S)), (C3(S, $\mathcal R^{\mathrm{EFCE}}$)) and Equations (7)–(11) — admits a real solution.
--
--   Differences from the source:
--   - encoding: conditional expectations E_μ(U_i | ·) (quotients by the probability of the event) → inequalities multiplied out by the common denominator; reason: equivalent when the event has positive probability; when it has probability 0 the quotients are undefined and both sides are 0
--   - encoding: variables of Sys(S) indexed by the paper's index sets → real functions on all indices, unconstrained outside the paper's index sets; reason: unused variables occur in no constraint, so solvability is unchanged
--   - encoding: players 1..n, abstract information sets and action sets → players Fin n, information sets and actions numbered 0, 1, …, the tree on a finite node type with labelled parent edges; reason: Lean convention; every finite game has such a description and renaming changes no instance
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 7, p. 34

import Mathlib
import Definitions.hex_28.hex_45.Def_OptCorrEqEFG_CorrEq
import Definitions.hex_9e.hex_e4.Def_OptCorrEqEFG_Sys

set_option autoImplicit false

namespace OptCorrEqEFG

open EFG

/-- **Proposition 7** (Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Proposition 7, p. 34). Given an extensive-form game with perfect recall, there
exists a correlation plan `μ` in EFCE with `E_μ(ω) ≥ λ` if and only if there exists `S ⊆ Σ` with
`|S| ≤ |𝓡^EFCE| + 1` such that `Sys(S)` admits a solution.

**Formalization Note.** The game is well-formed with perfect recall; `ω` is the linear objective
with rational coefficients `ω_i` and `λ` a rational threshold. `Sys(S)` is `SysEFCE`: (C1(S)), (C2(S)), (C3(S, 𝓡^EFCE)) and Equations (7)–(11), solvable in real numbers. -/
theorem proposition_7 {V : Type} [Fintype V] [DecidableEq V] (G : EFG V) (hG : G.WellFormed)
    (hPR : G.PerfectRecall) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (∃ μ : G.Prof → ℝ, G.IsPlan μ ∧ G.IsEFCE μ ∧ (lam : ℝ) ≤ G.expObj μ ω) ↔
      ∃ S : Finset G.Prof, S.card ≤ G.relEFCE.card + 1 ∧ G.SysEFCE ω lam S := by sorry

end OptCorrEqEFG
