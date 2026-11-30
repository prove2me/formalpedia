-- Prove2me | Theorems.hex_72.hex_43.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_isPotential_alt_c652c106eeb2
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_isPotential_alt_c652c106eeb2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:14:05.782184+00:00
-- url     : https://prove2.me/theorems/7243a9ef-2b49-4f3c-95d9-c85278122435
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error is Potential alt c652c106eeb2: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error is Potential alt c652c106eeb2
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error is Potential alt c652c106eeb2 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error is Potential alt c652c106eeb2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L163-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L163-L166

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {D : ℕ} {W : Type} [TopologicalSpace W]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_isPotential_alt_c652c106eeb2 (S : UIData D W) {t : ℝ} (ht : 0 < t) (h0t : S.ell₀ ≤ ell t)
    (i : Fin (D + 1)) : IsPotential S.A (S.T t i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassError».«isPotential_alt» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_isPotential_alt_c652c106eeb2
