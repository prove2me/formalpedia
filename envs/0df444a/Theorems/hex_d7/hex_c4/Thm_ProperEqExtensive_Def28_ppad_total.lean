-- Prove2me | Theorems.hex_d7.hex_c4.Thm_ProperEqExtensive_Def28_ppad_total
-- name    : ProperEqExtensive.Def28.ppad_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:21:58.604627+00:00
-- url     : https://prove2.me/theorems/d7c4dd86-507b-5995-b7ef-d79c730bd3cd
-- title:
--   The PPAD problem is total (PL circuits have rational fixed points)
-- statement:
--   The canonical PPAD problem is total: every piecewise linear arithmetic circuit mapping the cube into itself has an exact rational fixed point.
--
--   Consider the search problem of Definition 2.8. An instance is a piecewise linear arithmetic circuit $f:[0,1]^n\to[0,1]^n$: gates $+,-,\max,\min$, rational constants, and multiplications in which one operand is a constant gate. A solution is a rational point $x\in\mathbb Q^n\cap[0,1]^n$ with
--
--   $$
--   f(x)=x \qquad\text{exactly}.
--   $$
--
--   Strings that encode no instance accept every answer. Then every input has at least one solution. In particular, every such $f$ has a fixed point with rational coordinates.
--
--   This is the second half of the remark after Definitions 2.7 and 2.8 of the source: "Brouwer's fixed point theorem guarantees that both problems are total, and piecewise linearity guarantees the existence of an efficiently-representable exact fixed point [Etessami and Yannakakis 2007] in the latter case." The present statement asserts existence of a rational exact fixed point, which is what totality of the PPAD problem requires. It does not assert the bit-size bound.
--
--   **Formalization Note** The problem is `ppadProblem` of the platform definition `ProperEqExtensive_Circuit`, with piecewise linearity `Circuit.IsPL`, and totality is `SearchProblem.Total`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2.1, p. 6 (PDF p. 8): Definition 2.8 and the following sentence ('Brouwer's fixed point theorem guarantees that both problems are total, and piecewise linearity guarantees the existence of an efficiently-representable exact fixed point Etessami and Yannakakis [2007] in the latter case').

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Def28

open ProperEqExtensive

theorem ppad_total : ppadProblem.Total := by sorry

end ProperEqExtensive.Def28
