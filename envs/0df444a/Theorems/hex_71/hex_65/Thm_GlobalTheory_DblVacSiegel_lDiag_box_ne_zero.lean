-- Prove2me | Theorems.hex_71.hex_65.Thm_GlobalTheory_DblVacSiegel_lDiag_box_ne_zero
-- name    : GlobalTheory.DblVacSiegel.lDiag_box_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:36:01.521313+00:00
-- url     : https://prove2.me/theorems/7165a6e3-73a7-5101-97df-f2bd82394603
-- title:
--   Dbl Vac Siegel: l Diag box ne zero
-- statement:
--   The Dbl Vac Siegel construction uses the l Diag box ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalStabilizerDoubledVacuumEigenvalueEqOne.lean#L52-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalStabilizerDoubledVacuumEigenvalueEqOne.lean#L52-L88

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesFactorizableRestrictionFinite
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_4f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalStabilizerDoubledVacuumEigenvalueEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacSiegel
open MeasureTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblVacSiegel.lDiag_box_ne_zero (hF : IsTotallyReal F) {κ : Type} [Fintype κ] {Ψ : (κ → AF F) → ℂ}
    (hΨ : Ψ ∈ schA F κ) (h0 : Ψ ≠ 0) : DiagForm.lDiag F κ (boxFun Ψ fun x => star (Ψ x)) ≠ 0 := by sorry
