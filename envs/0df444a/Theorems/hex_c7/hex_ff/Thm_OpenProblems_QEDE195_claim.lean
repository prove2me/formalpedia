-- Prove2me | Theorems.hex_c7.hex_ff.Thm_OpenProblems_QEDE195_claim
-- name    : OpenProblems.QEDE195.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:58:52.071403+00:00
-- url     : https://prove2.me/theorems/c7ffe0d7-82c6-4788-af9f-fd2bbeb0fa18
-- title:
--   Is the Held–Karp integrality ratio for asymmetric TSP equal to 2?
-- statement:
--   Let $n\ge2$ and $c:[n]\times[n]\to\mathbb R_{\ge0}$ with $c(u,w)\le c(u,v)+c(v,w)$ for all $u,v,w$ (not necessarily symmetric). Let $x\ge0$ be defined on arcs $(u,v)$, $u\ne v$, with $x(\delta^+(v))=x(\delta^-(v))=1$ for all $v$ and $x(\delta^+(S))\ge1$ for all $\emptyset\ne S\subsetneq[n]$. Prove or disprove: there is a cyclic ordering $v_1,\dots,v_n$ of $[n]$ with $\sum_{i=1}^n c(v_i,v_{i+1})\le 2\sum_{(u,v)}c(u,v)x_{uv}$ (indices mod $n$). Since the integrality ratio is known to be $\ge2$ (Charikar–Goemans–Karloff), a proof shows it equals $2$.
-- source:
--   QED open problem QED-E195, https://floration.github.io/QED/#QED-E195

import Mathlib
import Definitions.hex_8f.hex_ab.Def_QED_E195

namespace OpenProblems.QEDE195
theorem claim : Claim := by sorry
end OpenProblems.QEDE195
