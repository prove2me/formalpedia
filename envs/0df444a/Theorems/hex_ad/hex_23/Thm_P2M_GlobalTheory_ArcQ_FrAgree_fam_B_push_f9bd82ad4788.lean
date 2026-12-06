-- Prove2me | Theorems.hex_ad.hex_23.Thm_P2M_GlobalTheory_ArcQ_FrAgree_fam_B_push_f9bd82ad4788
-- name    : P2M_GlobalTheory_ArcQ_FrAgree_fam_B_push_f9bd82ad4788
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:47:27.062836+00:00
-- url     : https://prove2.me/theorems/ad2312ef-4388-5bea-81b5-120e1d909f31
-- title:
--   P2 M Global Theory Arc Q Fr Agree fam B push f9bd82ad4788: P2 M Global Theory Arc Q Fr Agree fam B push f9bd82ad4788
-- statement:
--   The P2 M Global Theory Arc Q Fr Agree fam B push f9bd82ad4788 construction uses the P2 M Global Theory Arc Q Fr Agree fam B push f9bd82ad4788 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingThick.lean#L99-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingThick.lean#L99-L117

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀]

theorem P2M_GlobalTheory_ArcQ_FrAgree_fam_B_push_f9bd82ad4788 {D : DegPre R₀} {D' : DegPre R} {f : Sp R ⟶ Sp R₀} {Φ : D'.P.A.left ⟶ D.P.A.left}
    (gp : IsGrpPullback D'.P.A D.P.A f Φ) {x : D'.X} {x₀ : D.X} (hc : (D'.c x).left ≫ Φ = f ≫ (D.c x₀).left)
    (κ : Fin 4) : D'.famφB x κ ≫ Φ = Φ ≫ D.famφB x₀ κ := by sorry

alias «GlobalTheory».«ArcQ».«FrAgree».«famφB_push» := P2M_GlobalTheory_ArcQ_FrAgree_fam_B_push_f9bd82ad4788
