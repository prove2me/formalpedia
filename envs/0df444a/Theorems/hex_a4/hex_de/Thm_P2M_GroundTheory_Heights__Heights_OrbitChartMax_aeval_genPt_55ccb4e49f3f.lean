-- Prove2me | Theorems.hex_a4.hex_de.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMax_aeval_genPt_55ccb4e49f3f
-- name    : P2M_GroundTheory_Heights__Heights_OrbitChartMax_aeval_genPt_55ccb4e49f3f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T04:14:11.124044+00:00
-- url     : https://prove2.me/theorems/a4de4892-1be3-48e2-8b1d-48eb7f9c6b27
-- title:
--   P2 M Ground Theory Heights  Heights Orbit Chart Max aeval gen Pt 55ccb4e49f3f: P2 M Ground Theory Heights  Heights Orbit Chart Max aeval gen Pt 55ccb4e49f3f
-- statement:
--   The P2 M Ground Theory Heights  Heights Orbit Chart Max aeval gen Pt 55ccb4e49f3f construction uses the P2 M Ground Theory Heights  Heights Orbit Chart Max aeval gen Pt 55ccb4e49f3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightComparison/POrbitChartMax.lean#L164-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightComparison/POrbitChartMax.lean#L164-L174

import Mathlib
import Definitions.hex_a7.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightOrbitChartMax
import Definitions.hex_7c.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PSubringPrimeMaximal
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_df.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G
noncomputable section
open GroundTheory.Heights₂.Heights.OrbitChartMax
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable (V : Ideal (MvPolynomial (Coord n) ℤ)) [V.IsPrime]
omit [Fintype ι] [DecidableEq ι] [V.IsPrime]

theorem P2M_GroundTheory_Heights__Heights_OrbitChartMax_aeval_genPt_55ccb4e49f3f (F : MvPolynomial (Coord n) ℤ) :
    aeval (genPt V) F = algebraMap _ (FractionRing (MvPolynomial (Coord n) ℤ ⧸ V))
      (Ideal.Quotient.mk V F) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«OrbitChartMax».«aeval_genPt» := P2M_GroundTheory_Heights__Heights_OrbitChartMax_aeval_genPt_55ccb4e49f3f
