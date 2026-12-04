-- Prove2me | Theorems.hex_c8.hex_69.Thm_GlobalTheory_FiniteGroupSchemeLength_isClosed_singleton_of_isFinite
-- name    : GlobalTheory.FiniteGroupSchemeLength.isClosed_singleton_of_isFinite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:57:04.164373+00:00
-- url     : https://prove2.me/theorems/c8697910-107a-5ab7-81d0-c15bcc0f6c96
-- title:
--   Finite Group Scheme Length: is Closed singleton of is Finite
-- statement:
--   The Finite Group Scheme Length construction uses the is Closed singleton of is Finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGroupSchemeStalkLengthConstant.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGroupSchemeStalkLengthConstant.lean#L23-L30

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_d1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupSchemeStalkLengthConstant
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FiniteGroupSchemeLength

theorem GlobalTheory.FiniteGroupSchemeLength.isClosed_singleton_of_isFinite {k : Type} [Field k] {H : Scheme.{0}}
    (f : H ⟶ Spec (CommRingCat.of k)) [IsFinite f] (z : H) : IsClosed ({z} : Set H) := by sorry
