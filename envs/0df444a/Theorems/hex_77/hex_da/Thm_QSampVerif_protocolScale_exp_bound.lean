-- Prove2me | Theorems.hex_77.hex_da.Thm_QSampVerif_protocolScale_exp_bound
-- name    : QSampVerif.protocolScale_exp_bound
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-16T15:46:25.178057+00:00
-- url     : https://prove2.me/theorems/77daf458-7418-5365-a41b-d7b7ee2e5509
-- title:
--   The security scale bounds the joint input size
-- statement:
--   For every security parameter $\lambda$ and target size $g$, the verifier scale $\mu(\lambda,g)$ satisfies
--
--   $$\lambda+g+1\le e^{\mu(\lambda,g)}.$$
--
--   This estimate relates joint input size to the scale used for the verifier’s error bounds.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SecurityParameters.lean#L12-L29

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
import Definitions.hex_cd.hex_0f.Def_CVQC_ProtocolScale

set_option autoImplicit false

open QSampVerif

theorem QSampVerif.protocolScale_exp_bound (lam g : ℕ) : (lam + g + 1 : ℝ) ≤ Real.exp (protocolScale lam g) := by sorry
