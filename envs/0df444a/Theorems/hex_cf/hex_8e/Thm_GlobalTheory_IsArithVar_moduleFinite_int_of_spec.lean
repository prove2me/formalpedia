-- Prove2me | Theorems.hex_cf.hex_8e.Thm_GlobalTheory_IsArithVar_moduleFinite_int_of_spec
-- name    : GlobalTheory.IsArithVar.moduleFinite_int_of_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:57:05.199481+00:00
-- url     : https://prove2.me/theorems/cf8e1aad-853e-5127-a468-7fc6e951d956
-- title:
--   Is Arith Var: module Finite int of spec
-- statement:
--   The Is Arith Var construction uses the module Finite int of spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticZeroDimensionalFinite.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticZeroDimensionalFinite.lean#L7-L20

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_36.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticZeroDimensionalFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.IsArithVar.moduleFinite_int_of_spec : ∀ (k : Type) [CommRing k] (k' : Type) [CommRing k'] [IsDomain k'] [Algebra k k'],
    IsArithVar (spMap (algebraMap k k')) 0 → Module.Finite ℤ k' := by sorry
