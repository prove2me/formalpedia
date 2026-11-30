-- Prove2me | Theorems.hex_d5.hex_f6.Thm_OpenProblems_QEDE187_claim
-- name    : OpenProblems.QEDE187.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:46:14.247325+00:00
-- url     : https://prove2.me/theorems/d5f6b80f-1d07-5c18-9c26-03b7165e6bda
-- title:
--   Rademacher sums exceed √2 standard deviations with probability at most 1/8
-- statement:
--   For $n\ge1$ and $a\in\mathbb R^n$ with $\sum_i a_i^2=1$, let $\varepsilon_1,\dots,\varepsilon_n$ be i.i.d. uniform on $\{\pm1\}$. Prove $\Pr\big(\sum_i a_i\varepsilon_i>\sqrt2\big)\le 1/8$; equivalently $\#\{\varepsilon\in\{\pm1\}^n:\langle a,\varepsilon\rangle>\sqrt2\}\le 2^{n-3}$. (Equality is attained, e.g. $a=(1,1,1)/\sqrt3$.)
-- source:
--   QED open problem QED-E187, https://floration.github.io/QED/#QED-E187

import Mathlib
import Definitions.hex_78.hex_6d.Def_QED_E187

namespace OpenProblems.QEDE187
theorem claim : Claim := by sorry
end OpenProblems.QEDE187
