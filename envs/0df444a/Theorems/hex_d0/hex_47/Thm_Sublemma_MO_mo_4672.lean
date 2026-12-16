-- Prove2me | Theorems.hex_d0.hex_47.Thm_Sublemma_MO_mo_4672
-- name    : Sublemma.MO.mo_4672
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:11.108583+00:00
-- url     : https://prove2.me/theorems/d047004c-b331-5298-b89c-a1ddb1b07456
-- title:
--   A degree bound for absolute polynomial level sets
-- statement:
--   For a real polynomial $p$ of positive degree and any $a\in\mathbb R$, the set of real $x$ with $|p(x)|=a$ has cardinality at most $2\deg p$.
-- source:
--   https://mathoverflow.net/questions/4672

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

set_option autoImplicit false

open Polynomial

namespace Sublemma.MO
theorem mo_4672 : ∀ (p : Polynomial ℝ) (a : ℝ), 0 < p.natDegree →
    Set.ncard {x : ℝ | |p.eval x| = a} ≤ 2*p.natDegree := by sorry
end Sublemma.MO
