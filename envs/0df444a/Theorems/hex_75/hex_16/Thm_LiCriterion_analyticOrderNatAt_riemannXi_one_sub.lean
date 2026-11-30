-- Prove2me | Theorems.hex_75.hex_16.Thm_LiCriterion_analyticOrderNatAt_riemannXi_one_sub
-- name    : LiCriterion.analyticOrderNatAt_riemannXi_one_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:44.234824+00:00
-- url     : https://prove2.me/theorems/7516baa3-0135-5dc6-a234-886cf19b1b68
-- title:
--   Li Criterion: analytic Order Nat At riemann Xi one sub
-- statement:
--   The multiplicity of a zero is invariant under `ρ ↦ 1 - ρ`.  Together with `zero_pairing`
--   this says the pairing is a symmetry of the zero multiset, which is what makes the symmetrized
--   sum below the right notion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L97-L106
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/Fidelity.lean#L97-L106

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
set_option autoImplicit false
open LiCriterion
open Complex

theorem LiCriterion.analyticOrderNatAt_riemannXi_one_sub (s : ℂ) :
    analyticOrderNatAt riemannXi (1 - s) = analyticOrderNatAt riemannXi s := by sorry
