-- Prove2me | Theorems.hex_73.hex_8f.Thm_GlobalTheory_TensorKFinite_smMap_zero
-- name    : GlobalTheory.TensorKFinite.smMap_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:30:24.470056+00:00
-- url     : https://prove2.me/theorems/738fa69e-8f2a-539e-bf7c-cd96204866b9
-- title:
--   Tensor KFinite: sm Map zero
-- statement:
--   The Tensor KFinite construction uses the sm Map zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorRawOfFrep.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorRawOfFrep.lean#L15-L17

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_00.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasicStatement
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_72.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorRawOfFrep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TensorKFinite
variable {k r : ℕ} {ι : Type} [Fintype ι]

theorem GlobalTheory.TensorKFinite.smMap_zero {R R' : Rep k r} {T : R.H → R'.H} (hT : SmMap R R' T) : T 0 = 0 := by sorry
