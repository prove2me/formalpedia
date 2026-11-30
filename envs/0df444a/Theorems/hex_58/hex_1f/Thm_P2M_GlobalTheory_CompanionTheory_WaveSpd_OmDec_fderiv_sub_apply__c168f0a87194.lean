-- Prove2me | Theorems.hex_58.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_WaveSpd_OmDec_fderiv_sub_apply__c168f0a87194
-- name    : P2M_GlobalTheory_CompanionTheory_WaveSpd_OmDec_fderiv_sub_apply__c168f0a87194
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:15.729237+00:00
-- url     : https://prove2.me/theorems/581f0875-2a8d-54f6-aa33-16e7a0dfef43
-- title:
--   P2 M Global Theory Companion Theory Wave Spd Om Dec fderiv sub apply  c168f0a87194: P2 M Global Theory Companion Theory Wave Spd Om Dec fderiv sub apply  c168f0a87194
-- statement:
--   The P2 M Global Theory Companion Theory Wave Spd Om Dec fderiv sub apply  c168f0a87194 construction uses the P2 M Global Theory Companion Theory Wave Spd Om Dec fderiv sub apply  c168f0a87194 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FderivZeroApply.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FderivZeroApply.lean#L21-L24

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_25.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FderivZeroApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.OmDec
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem P2M_GlobalTheory_CompanionTheory_WaveSpd_OmDec_fderiv_sub_apply__c168f0a87194 {f h : E → F} {g : E} (hf : DifferentiableAt ℝ f g)
    (hh : DifferentiableAt ℝ h g) (v : E) :
    fderiv ℝ (f - h) g v = fderiv ℝ f g v - fderiv ℝ h g v := by sorry

alias «GlobalTheory».«CompanionTheory».«WaveSpd».«OmDec».«fderiv_sub_apply'» := P2M_GlobalTheory_CompanionTheory_WaveSpd_OmDec_fderiv_sub_apply__c168f0a87194
