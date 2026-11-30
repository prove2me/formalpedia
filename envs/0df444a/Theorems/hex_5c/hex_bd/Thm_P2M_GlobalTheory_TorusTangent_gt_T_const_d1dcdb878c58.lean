-- Prove2me | Theorems.hex_5c.hex_bd.Thm_P2M_GlobalTheory_TorusTangent_gt_T_const_d1dcdb878c58
-- name    : P2M_GlobalTheory_TorusTangent_gt_T_const_d1dcdb878c58
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:11:05.079322+00:00
-- url     : https://prove2.me/theorems/5cbd428d-a58a-5cb2-96ce-5dbafe4d6b21
-- title:
--   P2 M Global Theory Torus Tangent gt T const d1dcdb878c58: P2 M Global Theory Torus Tangent gt T const d1dcdb878c58
-- statement:
--   The P2 M Global Theory Torus Tangent gt T const d1dcdb878c58 construction uses the P2 M Global Theory Torus Tangent gt T const d1dcdb878c58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean#L163-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean#L163-L171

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
variable {R : Type} [CommRing R] [IsDomain R] {D : Out.DegPre R} {T : Over (Spec (CommRingCat.of R))}

theorem P2M_GlobalTheory_TorusTangent_gt_T_const_d1dcdb878c58 (χ : D.X) (k : Fin 4) :
    ∃ x : Spec (CommRingCat.of R) ⟶ D.P.A.left, Out.DegPre.gtφT D T (Out.DegPre.zeroT D T) χ k = T.hom ≫ x := by sorry

alias «GlobalTheory».«TorusTangent».«gtφT_const» := P2M_GlobalTheory_TorusTangent_gt_T_const_d1dcdb878c58
