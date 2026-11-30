-- Prove2me | Theorems.hex_bc.hex_ac.Thm_OpenProblems_QEDE186_claim
-- name    : OpenProblems.QEDE186.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:46:26.568611+00:00
-- url     : https://prove2.me/theorems/bcac4d51-4dd2-4653-a882-c97691f6fcba
-- title:
--   Are the real multilinear Bohnenblust–Hille constants bounded?
-- statement:
--   For real $m$-linear $T:(\mathbb R^n)^m\to\mathbb R$ let $\|T\|=\sup\{|T(x^{(1)},\dots,x^{(m)})|:\|x^{(i)}\|_\infty\le1\}$ and let $B_{\mathbb R,m}=\sup_{n\ge1}\sup_{T\ne0}\big(\sum_{j\in[n]^m}|T(e_{j_1},\dots,e_{j_m})|^{\frac{2m}{m+1}}\big)^{\frac{m+1}{2m}}/\|T\|$. Prove or disprove: $\sup_{m\ge1}B_{\mathbb R,m}<\infty$. (Known: $2^{1-1/m}\le B_{\mathbb R,m}<1.3\,m^{0.365}$ for $m\ge14$; conjecturally $B_{\mathbb R,m}=2^{1-1/m}$.)
-- source:
--   QED open problem QED-E186, https://floration.github.io/QED/#QED-E186

import Mathlib
import Definitions.hex_d9.hex_80.Def_QED_E186

namespace OpenProblems.QEDE186
theorem claim : Claim := by sorry
end OpenProblems.QEDE186
