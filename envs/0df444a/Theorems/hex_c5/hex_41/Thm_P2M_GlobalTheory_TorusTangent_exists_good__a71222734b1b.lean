-- Prove2me | Theorems.hex_c5.hex_41.Thm_P2M_GlobalTheory_TorusTangent_exists_good__a71222734b1b
-- name    : P2M_GlobalTheory_TorusTangent_exists_good__a71222734b1b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:18:11.002056+00:00
-- url     : https://prove2.me/theorems/c541a373-5efe-525a-90b6-b66f9533d2a7
-- title:
--   P2 M Global Theory Torus Tangent exists good  a71222734b1b: P2 M Global Theory Torus Tangent exists good  a71222734b1b
-- statement:
--   The P2 M Global Theory Torus Tangent exists good  a71222734b1b construction uses the P2 M Global Theory Torus Tangent exists good  a71222734b1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean#L210-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsLocalRingDual.lean#L210-L212

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec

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

theorem P2M_GlobalTheory_TorusTangent_exists_good__a71222734b1b {Z : Scheme.{0}} (z : Z) : ∃ J, Good D.P.L z J := by sorry

alias «GlobalTheory».«TorusTangent».«exists_good'» := P2M_GlobalTheory_TorusTangent_exists_good__a71222734b1b
