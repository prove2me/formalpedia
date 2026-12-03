-- Prove2me | Theorems.hex_cd.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_snoc_elim0_1939a06267f1
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_snoc_elim0_1939a06267f1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:02:48.005876+00:00
-- url     : https://prove2.me/theorems/cd90e3e1-47de-5aae-91dd-42d22b61080c
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum snoc elim0 1939a06267f1: P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum snoc elim0 1939a06267f1
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum snoc elim0 1939a06267f1 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum snoc elim0 1939a06267f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveRatSectionSum.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveRatSectionSum.lean#L64-L69

import Mathlib
import Definitions.hex_d9.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveRatSectionSum
import Definitions.hex_f4.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFormNonvanishing
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_b4.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PWWArithVar
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Definitions.hex_37.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveRatSectionSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveRationalSectionSum
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_snoc_elim0_1939a06267f1 (X : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) :
    (Fin.snoc (Fin.elim0 : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) X : Fin (0 + 1) → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) =
      fun _ => X := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveRationalSectionSum».«snoc_elim0» := P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_snoc_elim0_1939a06267f1
