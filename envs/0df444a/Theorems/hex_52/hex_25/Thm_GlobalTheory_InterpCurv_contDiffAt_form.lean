-- Prove2me | Theorems.hex_52.hex_25.Thm_GlobalTheory_InterpCurv_contDiffAt_form
-- name    : GlobalTheory.InterpCurv.contDiffAt_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:04.005952+00:00
-- url     : https://prove2.me/theorems/522578a3-7686-581e-9c0b-56882e6f6be9
-- title:
--   Interp Curv: cont Diff At form
-- statement:
--   The Interp Curv construction uses the cont Diff At form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitian.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitian.lean#L38-L42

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
variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]

theorem GlobalTheory.InterpCurv.contDiffAt_form {k : WithTop ℕ∞} {H : (ι → ℂ) → Matrix n n ℂ} {z : ι → ℂ}
    (h : MContDiffAt k H z) (v w : n → ℂ) : ContDiffAt ℝ k (fun x => form (H x) v w) z := by sorry
