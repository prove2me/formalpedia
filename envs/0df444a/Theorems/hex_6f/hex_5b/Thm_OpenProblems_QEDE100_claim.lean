-- Prove2me | Theorems.hex_6f.hex_5b.Thm_OpenProblems_QEDE100_claim
-- name    : OpenProblems.QEDE100.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:52:15.440301+00:00
-- url     : https://prove2.me/theorems/6f5bf807-b323-43e9-8f70-8bc8abf59a16
-- title:
--   Improve H_1 <= 12 under EH alone
-- statement:
--   Let $H_1=\liminf_{n}(p_{n+1}-p_n)$. Let EH be the Elliott–Halberstam conjecture for the von Mangoldt function only (not GEH): for every $\varepsilon>0$ and $A>0$, $\sum_{q\le x^{1-\varepsilon}}|\psi(x;q,a_q)-\psi(x)/\varphi(q)|\ll_{\varepsilon,A} x/\log^A x$ uniformly over residues $a_q$ coprime to $q$. Claim: EH implies $H_1\le 10$, i.e. that there are infinitely many primes $p<q\le p+10$. (An unconditional proof of $H_1\le10$ also proves the Claim.) Further questions (not part of the formal claim): prove that no Selberg/Maynard-type sieve weight using EH alone can give $H_1<12$.
-- source:
--   QED open problem QED-E100, https://floration.github.io/QED/#QED-E100

import Mathlib
import Definitions.hex_82.hex_80.Def_QED_E100

namespace OpenProblems.QEDE100
theorem claim : Claim := by sorry
end OpenProblems.QEDE100
