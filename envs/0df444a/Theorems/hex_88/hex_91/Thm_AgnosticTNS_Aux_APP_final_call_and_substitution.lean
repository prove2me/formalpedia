-- Prove2me | Theorems.hex_88.hex_91.Thm_AgnosticTNS_Aux_APP_final_call_and_substitution
-- name    : AgnosticTNS.Aux.APP.final_call_and_substitution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:52:01.344029+00:00
-- url     : https://prove2.me/theorems/8891caf4-9a1c-58c6-872f-4a58c71753b6
-- title:
--   Final residual call and $\eta=\epsilon^2/(128n)$ substitution (proofs of Theorems 4.9, 4.10)
-- statement:
--   These are the parameter steps in the proofs of Theorems 4.9 and 4.10 (Appendix A of Caro–McHugh–Strelchuk) that convert the per-call cost into the stated copy bounds.
--
--   Let $T$ be a tree on $n$ vertices and let $b=b(T)$ be its leaf branching number (the parameter of Corollary 5.1). Let $d,\chi\ge1$, $\kappa\in\mathbb N$, and $\epsilon>0$.
--
--   1. **Substituting $\eta=\epsilon^2/(128n)$ (Eqs. (A.32), (A.34)–(A.35), (A.72), (A.75)–(A.76)).** Multiplying the factor $1/\eta^2$ of one tomography call by the number $n$ of calls gives
--   $$
--   \frac{n}{\eta^{2}}=\frac{128^{2}\,n^{3}}{\epsilon^{4}}.
--   $$
--   2. **Final residual call, MPS learner.** The residual call has rank one and dimension at most $d^\kappa$, so it is covered by the local bound: $d^{\kappa}\le\chi\,d^{\kappa+1}$.
--   3. **Final residual call, TTN learner, $n=1$.** The call has dimension $d$, and $d\le\chi\,d^{1+b\kappa}$.
--   4. **Final residual call, TTN learner, $n\ge2$.** Then $b\ge1$, and hence $d^{\kappa}\le\chi\,d^{1+b\kappa}$.
--
--   **Formalization Note** $b$ is the platform definition `AgnosticTNS.leafBranching` (minimum over leaves of the maximal number of children when rooting at that leaf). Item 1 is stated with $\eta$ substituted; the identity also holds trivially for $n=0$ under Lean's division conventions.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Appendix A.1 proof of Theorem 4.9, Eqs. (A.32)-(A.35), p.70; Appendix A.2 proof of Theorem 4.10, Eqs. (A.72)-(A.76) and the paragraph after (A.76) ('If n = 1 ... If n ≥ 2, then b ≥ 1 and d^κ ≤ χd^{1+bκ}'), p.76

import Mathlib
import Definitions.hex_22.hex_7a.Def_AgnosticTNS_leafBranching
open AgnosticTNS

namespace AgnosticTNS.Aux.APP

theorem final_call_and_substitution (n d χ κ : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hd : 1 ≤ d)
    (hχ : 1 ≤ χ) (ε : ℝ) (hε : 0 < ε) :
    (n : ℝ) / (ε ^ 2 / (128 * n)) ^ 2 = 16384 * (n : ℝ) ^ 3 / ε ^ 4 ∧
    d ^ κ ≤ χ * d ^ (κ + 1) ∧
    d ≤ χ * d ^ (1 + leafBranching T * κ) ∧
    (2 ≤ n → 1 ≤ leafBranching T ∧ d ^ κ ≤ χ * d ^ (1 + leafBranching T * κ)) := by sorry

end AgnosticTNS.Aux.APP
