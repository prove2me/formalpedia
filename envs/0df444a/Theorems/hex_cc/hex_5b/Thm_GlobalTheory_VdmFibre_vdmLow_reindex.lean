-- Prove2me | Theorems.hex_cc.hex_5b.Thm_GlobalTheory_VdmFibre_vdmLow_reindex
-- name    : GlobalTheory.VdmFibre.vdmLow_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:15:23.088684+00:00
-- url     : https://prove2.me/theorems/cc5bac01-b2ca-5504-9eb3-2ec0c1bba491
-- title:
--   Vdm Fibre: vdm Low reindex
-- statement:
--   The Vdm Fibre construction uses the vdm Low reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L159-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L159-L177

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.CovTestDR
noncomputable section
open GlobalTheory GlobalTheory.VdmFibre

theorem GlobalTheory.VdmFibre.vdmLow_reindex {ι : Type} {N j : ℕ} (h : j ≤ N) (τ : ι) :
    (∏ a : Fin N, ∏ b : Fin N, if a < b ∧ (b : ℕ) < j then (X (τ, b) - X (τ, a) : MvPolynomial (ι × Fin N) ℝ) else 1) =
      ∏ a : Fin j, ∏ b : Fin j, if a < b then
        (X (τ, blockEquiv h (Sum.inl b)) - X (τ, blockEquiv h (Sum.inl a)) : MvPolynomial (ι × Fin N) ℝ) else 1 := by sorry
