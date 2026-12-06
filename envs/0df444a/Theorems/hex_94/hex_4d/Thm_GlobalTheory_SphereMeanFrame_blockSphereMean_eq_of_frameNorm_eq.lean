-- Prove2me | Theorems.hex_94.hex_4d.Thm_GlobalTheory_SphereMeanFrame_blockSphereMean_eq_of_frameNorm_eq
-- name    : GlobalTheory.SphereMeanFrame.blockSphereMean_eq_of_frameNorm_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:02:21.380381+00:00
-- url     : https://prove2.me/theorems/944d4b88-a1c7-5341-9e54-976d3b4f0537
-- title:
--   Sphere Mean Frame: block Sphere Mean eq of frame Norm eq
-- statement:
--   The Sphere Mean Frame construction uses the block Sphere Mean eq of frame Norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockSphereMeanEqOfFrameNormEq.lean#L70-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockSphereMeanEqOfFrameNormEq.lean#L70-L94

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SjIffJensenInequality
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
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
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt MeasureTheory
open GlobalTheory GlobalTheory.SphereMeanFrame
open GlobalTheory.IndefiniteRowSideFullHecke.UnitSphereMeasure
set_option autoImplicit false
open MvPolynomial NumberField Module MeasureTheory

theorem GlobalTheory.SphereMeanFrame.blockSphereMean_eq_of_frameNorm_eq : ∀ (B N : ℕ) (A A' : Matrix (Fin N) (Fin N) ℂ),
    A.det ≠ 0 → A'.det ≠ 0 → (∀ z, _root_.GlobalTheory.ChowHt.frameNorm A z = _root_.GlobalTheory.ChowHt.frameNorm A' z) →
    ∀ f : MvPolynomial (Fin B × Fin N) ℂ,
      _root_.ReciprocityTheory.MultiplicativeHeights.blockSphereMean B N (_root_.GlobalTheory.ChowHt.linSubst A f) = _root_.ReciprocityTheory.MultiplicativeHeights.blockSphereMean B N (_root_.GlobalTheory.ChowHt.linSubst A' f) := by sorry
