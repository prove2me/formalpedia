-- Prove2me | Theorems.hex_90.hex_9c.Thm_P2M_GlobalTheory_T_isFinite_iff_finite_ker__c0277d9719f2
-- name    : P2M_GlobalTheory_T_isFinite_iff_finite_ker__c0277d9719f2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:35:19.839926+00:00
-- url     : https://prove2.me/theorems/909c6f58-cddd-52f4-b6e7-dd078bdfcbfa
-- title:
--   P2 M Global Theory T is Finite iff finite ker  c0277d9719f2: P2 M Global Theory T is Finite iff finite ker  c0277d9719f2
-- statement:
--   The P2 M Global Theory T is Finite iff finite ker  c0277d9719f2 construction uses the P2 M Global Theory T is Finite iff finite ker  c0277d9719f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteIffFiniteKerStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteIffFiniteKerStatement.lean#L10-L11

import Mathlib
import Definitions.hex_44.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffFiniteKer
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_b0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteIffFiniteKerStatement
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isFinite_iff_finite_ker__c0277d9719f2 : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B), IsFinite f.hom.left ↔ Finite (ptMap f).ker := by sorry

alias «GlobalTheory».«T».«isFinite_iff_finite_ker'» := P2M_GlobalTheory_T_isFinite_iff_finite_ker__c0277d9719f2
