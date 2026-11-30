-- Prove2me | Theorems.hex_8a.hex_9f.Thm_OpenProblems_QEDE130_claim
-- name    : OpenProblems.QEDE130.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:49:56.13549+00:00
-- url     : https://prove2.me/theorems/8a9f9afd-2e1e-5d45-adb4-9b670439c86c
-- title:
--   Sign uncertainty on the line: reach 1/2
-- statement:
--   With $\hat f(\xi)=\int_{\mathbb{R}}f(x)e^{-2\pi i x\xi}dx$, let $\mathcal{A}_+$ be the set of nonzero real-valued even continuous $f\in L^1(\mathbb{R})$ with $\hat f\in L^1(\mathbb{R})$, $f(0)\le0$, $\hat f(0)\le0$, and $f,\hat f$ eventually nonnegative; for real $g$ put $A(g)=\inf\{r>0: g(x)\ge0\text{ for all }|x|\ge r\}$. Prove $A(f)A(\hat f)\ge 1/4$ for all $f\in\mathcal{A}_+$, i.e. $\mathbb{A}_+(1):=\inf_{f\in\mathcal A_+}\sqrt{A(f)A(\hat f)}\ge 1/2$ (currently $0.45\le\mathbb{A}_+(1)\le 0.5671$).
-- source:
--   QED open problem QED-E130, https://floration.github.io/QED/#QED-E130

import Mathlib
import Definitions.hex_6a.hex_fb.Def_QED_E130

namespace OpenProblems.QEDE130
theorem claim : Claim := by sorry
end OpenProblems.QEDE130
