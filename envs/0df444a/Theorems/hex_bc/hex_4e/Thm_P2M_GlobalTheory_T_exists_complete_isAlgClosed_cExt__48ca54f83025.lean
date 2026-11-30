-- Prove2me | Theorems.hex_bc.hex_4e.Thm_P2M_GlobalTheory_T_exists_complete_isAlgClosed_cExt__48ca54f83025
-- name    : P2M_GlobalTheory_T_exists_complete_isAlgClosed_cExt__48ca54f83025
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:29.320316+00:00
-- url     : https://prove2.me/theorems/bc4efc2d-4ae0-5955-b255-2f96380ba18b
-- title:
--   P2 M Global Theory T exists complete is Alg Closed c Ext  48ca54f83025: P2 M Global Theory T exists complete is Alg Closed c Ext  48ca54f83025
-- statement:
--   The P2 M Global Theory T exists complete is Alg Closed c Ext  48ca54f83025 construction uses the P2 M Global Theory T exists complete is Alg Closed c Ext  48ca54f83025 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCompleteIsAlgClosedCExtStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCompleteIsAlgClosedCExtStatement.lean#L11-L12

import Mathlib
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteIsAlgClosedCExtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_complete_isAlgClosed_cExt__48ca54f83025 : ∀ (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (K : Type) [Field K] [Algebra (FractionRing W) K] [Algebra.IsAlgebraic (FractionRing W) K], ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (_ : Algebra (FractionRing W) C) (gam : K →+* C), (∀ x, gam (algebraMap (FractionRing W) K x) = algebraMap (FractionRing W) C x) ∧ CExt W (IsLocalRing.maximalIdeal W) C := by sorry

alias «GlobalTheory».«T».«exists_complete_isAlgClosed_cExt'» := P2M_GlobalTheory_T_exists_complete_isAlgClosed_cExt__48ca54f83025
