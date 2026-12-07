-- Prove2me | Theorems.hex_da.hex_b5.Thm_PositivityTheory_RgBcC_Bridge_atW_eq
-- name    : PositivityTheory.RgBcC.Bridge.atW_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:39:28.554262+00:00
-- url     : https://prove2.me/theorems/dab5457c-8ec3-5393-96b9-fc4d2bde9842
-- title:
--   Bridge: at W eq
-- statement:
--   The Bridge construction uses the at W eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/PChart.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/PChart.lean#L94-L101

import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_d3.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenter
import Definitions.hex_79.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapSingleAtEmb
import Mathlib
import Definitions.hex_a6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterThetaInvariantExponent
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_PChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep Polynomial Finset
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Bridge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.RgBcC.Bridge.atW_eq (w : InfinitePlace E) (x : Matrix (Fin a) (Fin a) ℂ) :
    atW w x = linW w x + atW w 0 := by sorry
