-- Prove2me | Theorems.hex_cf.hex_67.Thm_WilliamsSSE_shiftEquivalence_computable
-- name    : WilliamsSSE.shiftEquivalence_computable
-- status  : Open
-- author  : @username
-- created : 2026-12-17T12:32:27.14951+00:00
-- url     : https://prove2.me/theorems/cf672bb0-3bcc-58c7-8a3e-277ecb08803f
-- title:
--   Shift equivalence of nonnegative integer matrices is computable
-- statement:
--   Let $D(n,x)$ denote the $n\times n$ matrix obtained from a finite list $x$ of nonnegative integers in row-major order, filling missing entries with zero and ignoring excess entries. All nonnegative orders are allowed. For $p=(c,d)$, put $A=D(c)$ and $B=D(d)$. Then
--
--   $$
--   \{p:A\sim_{\mathrm{SE}}B\}\quad \text{is a computable set}.
--   $$
--
--   Here shift equivalence means that for some positive integer $\ell$ and compatible nonnegative integral rectangular matrices $R,S$, one has $AR=RB$, $SA=BS$, $RS=A^\ell$ and $SR=B^\ell$. One algorithm must decide membership on every input.
--
--   This is the known comparison problem. Its answer supplies a necessary test for strong shift equivalence.
-- source:
--   M. Boyle, The work of Kim and Roush in symbolic dynamics, Acta Appl. Math. 126 (2013), §2, “Shift equivalence”, pp. 17–18 (author PDF pp. 1–2), https://math.umd.edu/~mboyle/papers/kimsymreview.pdf. K. H. Kim and F. W. Roush, Decidability of shift equivalence, Lecture Notes in Math. 1342 (1988), pp. 374–424. The coding includes empty matrices with the empty-sum convention.

import Definitions.hex_1e.hex_86.Def_WilliamsSSE_Matrices
import Mathlib.Computability.RE

set_option autoImplicit false

namespace WilliamsSSE

theorem shiftEquivalence_computable :
    ComputablePred (fun p : Code × Code => ShiftEquivalent (decode p.1) (decode p.2)) := by sorry

end WilliamsSSE
