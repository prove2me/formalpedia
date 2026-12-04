-- Prove2me | Theorems.hex_95.hex_4e.Thm_GlobalTheory_FiniteGroupSchemeLength_length_self_eq_of_ringEquiv
-- name    : GlobalTheory.FiniteGroupSchemeLength.length_self_eq_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:11:28.085288+00:00
-- url     : https://prove2.me/theorems/954e40ba-e109-57d6-90a7-66345f0d8bd4
-- title:
--   Finite Group Scheme Length: length self eq of ring Equiv
-- statement:
--   The Finite Group Scheme Length construction uses the length self eq of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGroupSchemeStalkLengthConstant.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGroupSchemeStalkLengthConstant.lean#L10-L21

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_d1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupSchemeStalkLengthConstant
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

theorem GlobalTheory.FiniteGroupSchemeLength.length_self_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by sorry
