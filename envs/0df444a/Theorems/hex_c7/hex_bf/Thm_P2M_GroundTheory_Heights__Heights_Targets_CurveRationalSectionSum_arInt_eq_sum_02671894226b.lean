-- Prove2me | Theorems.hex_c7.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_arInt_eq_sum_02671894226b
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_arInt_eq_sum_02671894226b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:02:51.026842+00:00
-- url     : https://prove2.me/theorems/c7bf14ef-ea83-5b23-bd91-ab3d129764c6
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum ar Int eq sum 02671894226b: P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum ar Int eq sum 02671894226b
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum ar Int eq sum 02671894226b construction uses the P2 M Ground Theory Heights  Heights Targets Curve Rational Section Sum ar Int eq sum 02671894226b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveRatSectionSum.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveRatSectionSum.lean#L38-L49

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

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_arInt_eq_sum_02671894226b {P : Ideal (MRing ι)} (hP : IsArithVar P 1) {X : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι}
    {s : MRing ι} {a : K → ℕ} (hXa : ∀ k, X.a k = a k) (hs : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog s a) :
    arInt P s X (Fin.elim0 : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) =
      ∑ᶠ q : projPts P, logNorm X s (Quot.out q : mcPts P) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveRationalSectionSum».«arInt_eq_sum» := P2M_GroundTheory_Heights__Heights_Targets_CurveRationalSectionSum_arInt_eq_sum_02671894226b
