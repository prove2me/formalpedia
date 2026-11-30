-- Prove2me | Theorems.hex_b2.hex_8f.Thm_OpenProblems_QEDE177_claim
-- name    : OpenProblems.QEDE177.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:46:31.669965+00:00
-- url     : https://prove2.me/theorems/b28fc50f-5134-4710-b716-d7c9b02a3769
-- title:
--   Decision-tree depth below the cube of degree
-- statement:
--   For $f:\{0,1\}^n\to\{0,1\}$ let $D(f)$ be the minimum depth of a deterministic decision tree computing $f$, and $\deg(f)$ the degree of the unique multilinear polynomial over $\mathbb R$ agreeing with $f$. Prove there exist $\varepsilon>0$ and $C$ such that $D(f)\le C\,\deg(f)^{3-\varepsilon}$ for all $n$ and all $f$. (Stronger, also open: $D(f)=O(\deg(f)^2)$, which would be tight up to log factors by pointer functions.)
-- source:
--   QED open problem QED-E177, https://floration.github.io/QED/#QED-E177

import Mathlib
import Definitions.hex_fc.hex_52.Def_QED_E177

namespace OpenProblems.QEDE177
theorem claim : Claim := by sorry
end OpenProblems.QEDE177
