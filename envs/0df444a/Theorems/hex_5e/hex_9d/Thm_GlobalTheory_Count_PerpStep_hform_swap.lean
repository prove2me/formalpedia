-- Prove2me | Theorems.hex_5e.hex_9d.Thm_GlobalTheory_Count_PerpStep_hform_swap
-- name    : GlobalTheory.Count.PerpStep.hform_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:30:30.831134+00:00
-- url     : https://prove2.me/theorems/5e9dc944-fa42-48e4-87f2-3a9c8e3a1017
-- title:
--   Perp Step: hform swap
-- statement:
--   The Perp Step construction uses the hform swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrthogonalCanonicalFiltrationStepsAutPoint.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrthogonalCanonicalFiltrationStepsAutPoint.lean#L34-L40

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.PerpStep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
omit [NumberField K]

theorem GlobalTheory.Count.PerpStep.hform_swap {J : Matrix (Fin n) (Fin n) K} (hJ : Formalism.UG.IsHerm (starRingEnd K) J)
    (y z : Fin n → K) :
    Formalism.UG.hform (starRingEnd K) J y z = star (Formalism.UG.hform (starRingEnd K) J z y) := by sorry
