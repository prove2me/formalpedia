-- Prove2me | Theorems.hex_9c.hex_8f.Thm_GlobalTheory_InterpCurv_ddbar_mul
-- name    : GlobalTheory.InterpCurv.ddbar_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:39:42.142445+00:00
-- url     : https://prove2.me/theorems/9c8ff549-2d80-5f2e-af7d-756523fc6f4f
-- title:
--   Interp Curv: ddbar mul
-- statement:
--   The Interp Curv construction uses the ddbar mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitian.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitian.lean#L11-L32

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_fe.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarFormInterpolatedHermitian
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
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv

theorem GlobalTheory.InterpCurv.ddbar_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {f g : E → ℂ} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) (ξ η : E) :
    ddbar (fun x => f x * g x) z ξ η = f z * ddbar g z ξ η + del f z ξ * dbar g z η
      + del g z ξ * dbar f z η + g z * ddbar f z ξ η := by sorry
