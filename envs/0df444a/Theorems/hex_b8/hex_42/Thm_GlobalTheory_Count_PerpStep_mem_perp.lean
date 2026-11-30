-- Prove2me | Theorems.hex_b8.hex_42.Thm_GlobalTheory_Count_PerpStep_mem_perp
-- name    : GlobalTheory.Count.PerpStep.mem_perp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:13:37.197273+00:00
-- url     : https://prove2.me/theorems/b842bdc4-2c68-4596-9222-17052838bce7
-- title:
--   Perp Step: mem perp
-- statement:
--   The Perp Step construction uses the mem perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrthogonalCanonicalFiltrationStepsAutPoint.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrthogonalCanonicalFiltrationStepsAutPoint.lean#L102-L104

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

theorem GlobalTheory.Count.PerpStep.mem_perp (J : Matrix (Fin n) (Fin n) K) (A S : Submodule (𝓞 K) (Fin n → K)) (y : Fin n → K) :
    y ∈ perp J A S ↔ y ∈ A ∧ ∀ s ∈ S, Formalism.UG.hform (starRingEnd K) J s y = 0 := by sorry
