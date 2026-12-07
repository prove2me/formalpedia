-- Prove2me | Theorems.hex_97.hex_a2.Thm_GlobalTheory_WeakHarmonicConv_dirDeriv_convolution
-- name    : GlobalTheory.WeakHarmonicConv.dirDeriv_convolution
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:28:33.874793+00:00
-- url     : https://prove2.me/theorems/97a2ba7b-9b45-5954-8b61-941eca85c5ce
-- title:
--   Weak Harmonic Conv: dir Deriv convolution
-- statement:
--   The Weak Harmonic Conv construction uses the dir Deriv convolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylLemmaMollifiedHarmonic.lean#L26-L32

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

theorem GlobalTheory.WeakHarmonicConv.dirDeriv_convolution (L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) {u g : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : ℂ) :
    (fun y => fderiv ℝ (convolution u g L volume) y v) =
      convolution u (fun y => fderiv ℝ g y v) L volume := by sorry
