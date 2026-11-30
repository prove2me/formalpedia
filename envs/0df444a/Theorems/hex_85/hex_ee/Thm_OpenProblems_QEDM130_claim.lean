-- Prove2me | Theorems.hex_85.hex_ee.Thm_OpenProblems_QEDM130_claim
-- name    : OpenProblems.QEDM130.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:57:35.694215+00:00
-- url     : https://prove2.me/theorems/85ee463f-3fc7-569c-854c-5fdbd08fc70f
-- title:
--   Positivity of order-6 linear recurrences: decidable?
-- statement:
--   For $a=(a_1,\dots,a_6)\in\mathbb Z^6$ and $c=(c_0,\dots,c_5)\in\mathbb Z^6$ let $u=u^{a,c}$ be defined by $u_n=c_n$ ($n<6$) and $u_{n+6}=\sum_{i=1}^6 a_iu_{n+6-i}$. Let $\mathrm{Pos}=\{(a,c)\in\mathbb Z^{12}: u^{a,c}_n\ge 0\ \forall n\in\mathbb N\}$. Problem: is $\mathrm{Pos}$ a decidable (computable) subset of $\mathbb Z^{12}$? Board Claim (either direction accepted): $\mathrm{Pos}$ is decidable, or $\mathrm{Pos}$ is undecidable.
-- source:
--   QED open problem QED-M130, https://floration.github.io/QED/#QED-M130

import Mathlib
import Definitions.hex_25.hex_ba.Def_QED_M130

namespace OpenProblems.QEDM130
theorem claim : Claim := by sorry
end OpenProblems.QEDM130
