-- Prove2me | Theorems.hex_aa.hex_98.Thm_GlobalTheory_TorusTangent_hasVal_spMap
-- name    : GlobalTheory.TorusTangent.hasVal_spMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:19:40.439212+00:00
-- url     : https://prove2.me/theorems/aa988270-aa32-5e40-b9d4-3a5d3fa951c8
-- title:
--   Torus Tangent: has Val sp Map
-- statement:
--   The Torus Tangent construction uses the has Val sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean#L221-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean#L221-L224

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
variable {A : Type} [CommRing A] [IsDomain A] {D : Out.DegPre A}
variable [IsLocalRing (DualNumber A)]
omit [IsLocalRing (DualNumber A)]

theorem GlobalTheory.TorusTangent.hasVal_spMap {ν : Out.GtPt D (epsR A)} {x : D.X} {c : Γ(Sp (DualNumber A), ⊤)ˣ} (hc : HasVal (ν.s x) c)
    {B : Type} [CommRing B] (ρ : DualNumber A →+* B) {z : Sp B} {J} (hJ : Good D.P.L z J) :
    (val (LB.pullGen D.P.L _ _ (ν.s x) (spMap ρ)) (𝟙 _) z J).val = toStkA z (ρ (valR (𝟙 _) ⊤ c.val)) := by sorry
