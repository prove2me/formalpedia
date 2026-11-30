-- Prove2me | Theorems.hex_77.hex_5b.Thm_OpenProblems_QEDE229_claim
-- name    : OpenProblems.QEDE229.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:05:19.087242+00:00
-- url     : https://prove2.me/theorems/775b9be0-7311-4507-b43c-8de55ea27eef
-- title:
--   Squares with no digit 7
-- statement:
--   Let $\mathcal A=\{m\ge1:\ \text{the decimal expansion of }m\text{ contains no digit }7\}$. Prove that $\#\{n\le x:\ n^2\in\mathcal A\}=x^{\,1+2\log_{10}(9/10)+o(1)}$ as $x\to\infty$ (exponent $\approx0.9085$). The lower bound $\ge x^{1+2\log_{10}(9/10)-o(1)}$ is the main difficulty; even an asymptotic for the count in some fixed base $q\le 10$ would be new.
-- source:
--   QED open problem QED-E229, https://floration.github.io/QED/#QED-E229

import Mathlib
import Definitions.hex_b3.hex_8c.Def_QED_E229

namespace OpenProblems.QEDE229
theorem claim : Claim := by sorry
end OpenProblems.QEDE229
