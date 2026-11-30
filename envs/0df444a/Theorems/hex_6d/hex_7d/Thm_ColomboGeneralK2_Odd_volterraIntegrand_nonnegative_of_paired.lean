-- Prove2me | Theorems.hex_6d.hex_7d.Thm_ColomboGeneralK2_Odd_volterraIntegrand_nonnegative_of_paired
-- name    : ColomboGeneralK2.Odd.volterraIntegrand_nonnegative_of_paired
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:39.994495+00:00
-- url     : https://prove2.me/theorems/6d7dc102-348f-543b-86c1-b45b03a94e2c
-- title:
--   Odd: volterra Integrand nonnegative of paired
-- statement:
--   On the common nonzero support of the two step determinants, the ordered
--   variables remain paired: `a_i<s_i<u_i<b_i`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L901-L919
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L901-L919

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.volterraIntegrand_nonnegative_of_paired {m q : Nat}
    {x : Fin (2 * m) → Real} {s u a b : Fin m → Real}
    (hSplit : PairedSplitNonnegative q x)
    (hs : StrictMono s) (hu : StrictMono u) (hsu : Paired s u)
    (ha : StrictMono a) (hb : StrictMono b) :
    0 ≤ volterraIntegrand q x s u (a, b) := by sorry
