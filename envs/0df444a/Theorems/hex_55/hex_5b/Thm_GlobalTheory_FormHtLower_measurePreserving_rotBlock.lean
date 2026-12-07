-- Prove2me | Theorems.hex_55.hex_5b.Thm_GlobalTheory_FormHtLower_measurePreserving_rotBlock
-- name    : GlobalTheory.FormHtLower.measurePreserving_rotBlock
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:59:20.331326+00:00
-- url     : https://prove2.me/theorems/555bc4f5-2024-53a0-a1dc-d6029b2634c6
-- title:
--   Form Ht Lower: measure Preserving rot Block
-- statement:
--   The Form Ht Lower construction uses the measure Preserving rot Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurePreservingRotBlock.lean#L37-L41

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGaussAbsSupportFinite
import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiHomogeneousProd
import Definitions.hex_65.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingRotBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights MeasureTheory GlobalTheory.ChowHt
open GlobalTheory GlobalTheory.FormHtLower

theorem GlobalTheory.FormHtLower.measurePreserving_rotBlock {B n : ℕ} (b : Fin B) {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) (θ : ℝ) :
    MeasurePreserving (rotBlock b hu θ) (blockSphereProb B n) (blockSphereProb B n) := by sorry
