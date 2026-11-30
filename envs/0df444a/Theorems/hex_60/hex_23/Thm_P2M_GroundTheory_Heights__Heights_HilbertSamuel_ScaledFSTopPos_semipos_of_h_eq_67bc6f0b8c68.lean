-- Prove2me | Theorems.hex_60.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_semipos_of_h_eq_67bc6f0b8c68
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_semipos_of_h_eq_67bc6f0b8c68
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:49:55.780317+00:00
-- url     : https://prove2.me/theorems/60233795-ba94-5dd2-a3fe-9d0805608f2e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSTop Pos semipos of h eq 67bc6f0b8c68: P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSTop Pos semipos of h eq 67bc6f0b8c68
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSTop Pos semipos of h eq 67bc6f0b8c68 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSTop Pos semipos of h eq 67bc6f0b8c68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PScaledFSTopPos.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PScaledFSTopPos.lean#L38-L42

import Mathlib
import Definitions.hex_5d.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSTopPos
import Definitions.hex_37.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFSGeomDegPos
import Definitions.hex_1c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_b1.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_WhittakerFunctional
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_63.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSTopPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ScaledFSTopPos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_semipos_of_h_eq_67bc6f0b8c68 {P0 P : Ideal (MRing ι)} {A B : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} (h : A.h = B.h)
    (hA : IsSemipositiveRel P0 P A) : IsSemipositiveRel P0 P B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ScaledFSTopPos».«semipos_of_h_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_semipos_of_h_eq_67bc6f0b8c68
