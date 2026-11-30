-- Prove2me | Theorems.hex_ad.hex_49.Thm_OpenProblems_QEDE158_claim
-- name    : OpenProblems.QEDE158.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:48:07.242462+00:00
-- url     : https://prove2.me/theorems/ad49e279-36c2-4d69-b352-b816b4d35866
-- title:
--   Once-reinforced random walk on Z^2: recurrent for some reinforcement?
-- statement:
--   Fix $\beta>1$. ORRW$(\beta)$ on $\mathbb Z^2$: $X_0=0$; let $E_t$ be the set of undirected nearest-neighbour edges traversed by $X$ up to time $t$, $w_t(e)=\beta$ if $e\in E_t$ and $w_t(e)=1$ otherwise, and $\Pr(X_{t+1}=y\mid X_0,\dots,X_t)=w_t(\{X_t,y\})/\sum_{z\sim X_t}w_t(\{X_t,z\})$ for $y\sim X_t$. Claim: there exists $\beta>1$ such that $\Pr(X_t=0\text{ for infinitely many }t)=1$.
-- source:
--   QED open problem QED-E158, https://floration.github.io/QED/#QED-E158

import Mathlib
import Definitions.hex_44.hex_31.Def_QED_E158

namespace OpenProblems.QEDE158
theorem claim : Claim := by sorry
end OpenProblems.QEDE158
