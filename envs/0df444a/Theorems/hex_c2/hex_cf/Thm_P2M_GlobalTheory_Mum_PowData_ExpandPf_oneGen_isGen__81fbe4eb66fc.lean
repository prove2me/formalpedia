-- Prove2me | Theorems.hex_c2.hex_cf.Thm_P2M_GlobalTheory_Mum_PowData_ExpandPf_oneGen_isGen__81fbe4eb66fc
-- name    : P2M_GlobalTheory_Mum_PowData_ExpandPf_oneGen_isGen__81fbe4eb66fc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:31:35.461973+00:00
-- url     : https://prove2.me/theorems/c2cf76a9-7479-552a-ac21-1afeb46275c0
-- title:
--   P2 M Global Theory Mum Pow Data Expand Pf one Gen is Gen  81fbe4eb66fc: P2 M Global Theory Mum Pow Data Expand Pf one Gen is Gen  81fbe4eb66fc
-- statement:
--   The P2 M Global Theory Mum Pow Data Expand Pf one Gen is Gen  81fbe4eb66fc construction uses the P2 M Global Theory Mum Pow Data Expand Pf one Gen is Gen  81fbe4eb66fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBiextensionExpansionGeneratorOfTauBimult.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBiextensionExpansionGeneratorOfTauBimult.lean#L56-L57

import Mathlib
import Definitions.hex_ab.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveValueOfRingElementPsiRelation
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBiextensionExpansionGeneratorOfTauBimult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.PolDeg GlobalTheory.CechPic
open GlobalTheory.Mum.PowData
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PowData GlobalTheory.Mum.PowData.ExpandPf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {K : Type} [Fintype K] {T : Over (Sp R)}
  (x : T ⟶ D.P.A) (y : K → (T ⟶ D.P.A))

theorem P2M_GlobalTheory_Mum_PowData_ExpandPf_oneGen_isGen__81fbe4eb66fc : (LB.oneGen D.P.L (Y := T.left)).IsGen := by sorry

alias «GlobalTheory».«Mum».«PowData».«ExpandPf».«oneGen_isGen'» := P2M_GlobalTheory_Mum_PowData_ExpandPf_oneGen_isGen__81fbe4eb66fc
