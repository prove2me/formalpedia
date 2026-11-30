-- Prove2me | Theorems.hex_a2.hex_1e.Thm_OpenProblems_QEDE232_claim
-- name    : OpenProblems.QEDE232.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:05:10.55334+00:00
-- url     : https://prove2.me/theorems/a21ee36c-9814-4aaa-96c1-29b36a2ab4a4
-- title:
--   Bombieri–Vinogradov for primes with a missing decimal digit
-- statement:
--   Let $\mathcal S$ be the set of positive integers with no digit $7$ in base $10$, and for $(a,q)=1$ let $\pi_{\mathcal S}(x;q,a)=\#\{p\le x \text{ prime}: p\in\mathcal S,\ p\equiv a \ (q)\}$, $\pi_{\mathcal S}(x)=\pi_{\mathcal S}(x;1,0)$. Prove there is $\theta>0$ such that for every $A>0$: $\sum_{q\le x^{\theta},\,(q,10)=1}\ \max_{(a,q)=1}\big|\pi_{\mathcal S}(x;q,a)-\pi_{\mathcal S}(x)/\varphi(q)\big|\ll_A \pi_{\mathcal S}(x)(\log x)^{-A}$.
-- source:
--   QED open problem QED-E232, https://floration.github.io/QED/#QED-E232

import Mathlib
import Definitions.hex_54.hex_7c.Def_QED_E232

namespace OpenProblems.QEDE232
theorem claim : Claim := by sorry
end OpenProblems.QEDE232
