-- Prove2me | Theorems.hex_9e.hex_91.Thm_GlobalTheory_UHContSmooth_range_mat
-- name    : GlobalTheory.UHContSmooth.range_mat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:02:17.640557+00:00
-- url     : https://prove2.me/theorems/9e91c30d-a070-5cc1-a253-cb6d81629028
-- title:
--   UHCont Smooth: range mat
-- statement:
--   The UHCont Smooth construction uses the range mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousRepSmoothOnUH.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousRepSmoothOnUH.lean#L58-L66

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousRepSmoothOnUH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.UHContSmooth
variable {n : ℕ}

theorem GlobalTheory.UHContSmooth.range_mat {H : Matrix (Fin n) (Fin n) ℂ} (hH : H * H = 1) :
    Set.range (mat (H := H)) = PI.UpqRep.UH H := by sorry
