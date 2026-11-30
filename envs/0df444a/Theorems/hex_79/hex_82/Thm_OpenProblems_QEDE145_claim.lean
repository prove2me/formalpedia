-- Prove2me | Theorems.hex_79.hex_82.Thm_OpenProblems_QEDE145_claim
-- name    : OpenProblems.QEDE145.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:49:17.606142+00:00
-- url     : https://prove2.me/theorems/7982b22c-46ec-43dd-ad96-3914fdce4962
-- title:
--   No perfect single-error-correcting code over a 6-letter alphabet
-- statement:
--   Let $H(n,6)=\{0,\dots,5\}^n$ with the Hamming distance $d$. Prove that for no $n\ge2$ is there $C\subseteq H(n,6)$ such that every $x\in H(n,6)$ has exactly one $c\in C$ with $d(x,c)\le1$. (Necessary conditions: $1+5n=2^a3^b$ and, by Lloyd's theorem, $6\mid 1+5n$, so $n\in\{7,19,43,97,115,259,\dots\}$. The cases $n=7$ (Golomb\u2013Posner) and $n=19$ (Heden\u2013Roos) are excluded.)
-- source:
--   QED open problem QED-E145, https://floration.github.io/QED/#QED-E145

import Mathlib
import Definitions.hex_db.hex_dc.Def_QED_E145

namespace OpenProblems.QEDE145
theorem claim : Claim := by sorry
end OpenProblems.QEDE145
