-- Prove2me | Theorems.hex_d7.hex_9a.Thm_OpenProblems_QEDM077_claim
-- name    : OpenProblems.QEDM077.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:50:18.646563+00:00
-- url     : https://prove2.me/theorems/d79a931b-4ee6-4a7e-ab10-c5ce2a2acf80
-- title:
--   Does Elliott–Halberstam refute the Alternative Hypothesis, now that RH and GRH are theorems?
-- statement:
--   Let $0<\gamma_1<\gamma_2<\dots$ be the distinct positive ordinates of zeros of $\zeta$ and $\tilde\gamma=\frac{\gamma}{2\pi}\log\gamma$. AH (arXiv:2508.10857, §1, after Baluyot 2016): there is a positive function $\psi$ with $\psi(\gamma)\to\infty$ and $\psi(\gamma)=o(\log\gamma)$ such that for every $n\ge1$ there is an integer $k_n\ge0$ with $\tilde\gamma_{n+1}-\tilde\gamma_n=\tfrac12k_n+O(|\gamma_{n+1}-\gamma_n|\,\psi(\gamma_n))$, with one implied constant for all $n$ (an every-gap statement, as in the paper). Claim: RH + GRH for all Dirichlet $L$-functions + the Elliott–Halberstam conjecture EH (level $1-\varepsilon$ for every $\varepsilon>0$, for $\Lambda$, uniformly over coprime residues) imply that AH fails. (RH and GRH-Dirichlet are now theorems, Alpöge 2026, so this asks whether EH alone implies ¬AH; they are kept as hypotheses to match the Lean statement.) Further questions (not part of the formal claim): the same with AH weakened to allow an exceptional set of zeros (the paper's Remark 2 notes its results survive this), and the variant with GEH in place of EH (a weaker statement). Scope note: the Lean-certified release (Lean FRO and Mathlib, Nov 2026) covers RH; the Lean claim keeps RH and GRH as hypotheses in any case, so it does not depend on the scope of that release.
-- source:
--   QED open problem QED-M077, https://floration.github.io/QED/#QED-M077

import Mathlib
import Definitions.hex_ae.hex_44.Def_QED_M077

namespace OpenProblems.QEDM077
theorem claim : Claim := by sorry
end OpenProblems.QEDM077
