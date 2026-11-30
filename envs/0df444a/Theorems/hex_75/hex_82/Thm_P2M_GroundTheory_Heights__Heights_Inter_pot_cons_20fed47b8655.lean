-- Prove2me | Theorems.hex_75.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Inter_pot_cons_20fed47b8655
-- name    : P2M_GroundTheory_Heights__Heights_Inter_pot_cons_20fed47b8655
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T06:13:50.72896+00:00
-- url     : https://prove2.me/theorems/75829ca4-03ac-584f-b538-064e1f35bdf4
-- title:
--   P2 M Ground Theory Heights  Heights Inter pot cons 20fed47b8655: P2 M Ground Theory Heights  Heights Inter pot cons 20fed47b8655
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter pot cons 20fed47b8655 construction uses the P2 M Ground Theory Heights  Heights Inter pot cons 20fed47b8655 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PDeLeSemiPos.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PDeLeSemiPos.lean#L24-L27

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_5c.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NoCommonComponentCoordinatesPlane
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_93.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_RegLine
import Definitions.hex_5c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsAddFirst
import Definitions.hex_77.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsRegLimit
import Definitions.hex_c3.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsMonoSemiPos
import Definitions.hex_0e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StRegCurvBound
import Definitions.hex_98.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StHorizNotMem
import Definitions.hex_3d.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDeLeSemiPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_pot_cons_20fed47b8655 {e : ℕ} (M : HermLine ι) (L : Fin e → HermLine ι) :
    pot (Fin.cons M L : Fin (e + 1) → HermLine ι) = Fin.cons (fun z => Real.log (M.h z)) (pot L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«pot_cons» := P2M_GroundTheory_Heights__Heights_Inter_pot_cons_20fed47b8655
