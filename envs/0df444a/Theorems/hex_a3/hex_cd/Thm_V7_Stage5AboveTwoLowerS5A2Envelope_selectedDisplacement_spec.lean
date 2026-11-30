-- Prove2me | Theorems.hex_a3.hex_cd.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_selectedDisplacement_spec
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.selectedDisplacement_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:52:24.072989+00:00
-- url     : https://prove2.me/theorems/a3cd63c3-6fed-4585-a2ed-5f5d46571ef7
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: selected Displacement spec
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the selected Displacement spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/EnvelopeDerivative.lean#L20-L30
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/EnvelopeDerivative.lean#L20-L30

import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Asymptotics
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.selectedDisplacement_spec (kernel : SmoothingKernelData p d)
    (chi : ℝ) (ell : Point d → ℝ) (x : Point d)
    (hex : ∃ v : Point d,
      IsInfimalMinimizer kernel chi ell x v ∧
        lpNorm p v ≤ chi - chi / 4) :
    IsInfimalMinimizer kernel chi ell x
        (selectedDisplacement kernel chi ell x) ∧
      lpNorm p (selectedDisplacement kernel chi ell x) ≤ chi - chi / 4 := by sorry
