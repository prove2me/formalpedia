-- Prove2me | Theorems.hex_7a.hex_a3.Thm_GlobalTheory_InterpDiff_mdel_interp
-- name    : GlobalTheory.InterpDiff.mdel_interp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:41:52.98018+00:00
-- url     : https://prove2.me/theorems/7aa3426e-dbed-4980-908d-9adb2f2e92f2
-- title:
--   Interp Diff: mdel interp
-- statement:
--   The Interp Diff construction uses the mdel interp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedConnectionDifference.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedConnectionDifference.lean#L8-L27

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_fb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.InterpDiff

theorem GlobalTheory.InterpDiff.mdel_interp {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    {H₀ H : (ι → ℂ) → Matrix n n ℂ} {s : (ι → ℂ) → ℝ} {z : ι → ℂ}
    (h0 : MContDiffAt 1 H₀ z) (h1 : MContDiffAt 1 H z) (hs : DifferentiableAt ℝ s z) (ξ : ι → ℂ) :
    mdel (interp H₀ H s) z ξ = mdel H₀ z ξ + ((s z : ℂ) • (mdel H z ξ + -mdel H₀ z ξ) +
      GlobalTheory.del (fun x => (s x : ℂ)) z ξ • (H z + -H₀ z)) := by sorry
