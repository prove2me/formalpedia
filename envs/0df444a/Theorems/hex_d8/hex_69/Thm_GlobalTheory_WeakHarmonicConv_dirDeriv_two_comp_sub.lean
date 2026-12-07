-- Prove2me | Theorems.hex_d8.hex_69.Thm_GlobalTheory_WeakHarmonicConv_dirDeriv_two_comp_sub
-- name    : GlobalTheory.WeakHarmonicConv.dirDeriv_two_comp_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:28:53.504714+00:00
-- url     : https://prove2.me/theorems/d8695cb9-463e-5d74-a00c-479b66522613
-- title:
--   Weak Harmonic Conv: dir Deriv two comp sub
-- statement:
--   The Weak Harmonic Conv construction uses the dir Deriv two comp sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L44-L50

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_e6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.WeakHarmonicConv

theorem GlobalTheory.WeakHarmonicConv.dirDeriv_two_comp_sub {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (x v y : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ (fun w => g (x - w)) y v) y v =
      fderiv ℝ (fun y => fderiv ℝ g y v) (x - y) v := by sorry
