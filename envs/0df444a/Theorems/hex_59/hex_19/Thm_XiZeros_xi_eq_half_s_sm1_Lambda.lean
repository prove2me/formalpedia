-- Prove2me | Theorems.hex_59.hex_19.Thm_XiZeros_xi_eq_half_s_sm1_Lambda
-- name    : XiZeros.xi_eq_half_s_sm1_Lambda
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:07:06.920684+00:00
-- url     : https://prove2.me/theorems/5919a25d-8491-4aaa-b694-91e418a1b4ff
-- title:
--   Xi Zeros: xi eq half s sm1 Lambda
-- statement:
--   ξ(s) equals (1/2) s(s-1) Λ(s) when s ≠ 0 and s ≠ 1.
--
--   This is the standard form of the xi function.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/XiZeros.lean#L62-L72
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/XiZeros.lean#L62-L72

import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
set_option autoImplicit false
open Complex
open scoped BigOperators
open XiZeros

theorem XiZeros.xi_eq_half_s_sm1_Lambda {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by sorry
