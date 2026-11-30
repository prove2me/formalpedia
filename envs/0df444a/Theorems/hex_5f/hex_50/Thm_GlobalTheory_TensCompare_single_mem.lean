-- Prove2me | Theorems.hex_5f.hex_50.Thm_GlobalTheory_TensCompare_single_mem
-- name    : GlobalTheory.TensCompare.single_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:57:15.879358+00:00
-- url     : https://prove2.me/theorems/5f50aee1-2faf-5a7a-b7b4-a32d0ee81e33
-- title:
--   Tens Compare: single mem
-- statement:
--   The Tens Compare construction uses the single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousOnOfSmoothOnH.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ContinuousOnOfSmoothOnH.lean#L71-L75

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt
import Definitions.hex_e3.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_SmoothDecompositionForms
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousRepSmoothOnUH
import Definitions.hex_c7.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CasimirEigenvalueCoefficients
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_5e.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_HeckeMultiplication
import Definitions.hex_52.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContinuousOnOfSmoothOnH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TensCompare
open GlobalTheory.IndefiniteRowSideFullHecke.SmoothDecompositionForms (HRep IsSmoothMap IsSmoothMapInto IsSmoothMapFrom IsSmoothDecomp IsSignedDecomp IsFormRep
  tensSmooth tensAct tensForm pureT contr LieWord Mx Ix)
variable {k r : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.TensCompare.single_mem (R : HRep k r) (c : ι) {v : R.H} (hv : v ∈ R.smooth) : Pi.single c v ∈ tensSmooth ι R := by sorry
