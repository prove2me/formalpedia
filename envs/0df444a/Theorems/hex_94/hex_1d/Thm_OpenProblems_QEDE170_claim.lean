-- Prove2me | Theorems.hex_94.hex_1d.Thm_OpenProblems_QEDE170_claim
-- name    : OpenProblems.QEDE170.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:47:31.0098+00:00
-- url     : https://prove2.me/theorems/941dec70-93a9-44a6-8ca5-d0453e903a37
-- title:
--   Are lower Bruhat intervals in S_n rank-unimodal?
-- statement:
--   For $w\in S_n$ let $f_k(w)=\#\{u\in S_n:\ u\le w\text{ in Bruhat order},\ \mathrm{inv}(u)=k\}$ for $0\le k\le\mathrm{inv}(w)$, where $u\le w$ iff $\#\{a\le i:u(a)\ge j\}\le\#\{a\le i:w(a)\ge j\}$ for all $i,j\in[n]$. Claim: for every $n$ and every $w\in S_n$ there is $m$ with $f_0(w)\le\dots\le f_m(w)\ge f_{m+1}(w)\ge\dots\ge f_{\mathrm{inv}(w)}(w)$.
-- source:
--   QED open problem QED-E170, https://floration.github.io/QED/#QED-E170

import Mathlib
import Definitions.hex_84.hex_62.Def_QED_E170

namespace OpenProblems.QEDE170
theorem claim : Claim := by sorry
end OpenProblems.QEDE170
