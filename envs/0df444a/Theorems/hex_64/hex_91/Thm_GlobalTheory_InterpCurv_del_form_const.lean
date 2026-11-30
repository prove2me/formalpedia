-- Prove2me | Theorems.hex_64.hex_91.Thm_GlobalTheory_InterpCurv_del_form_const
-- name    : GlobalTheory.InterpCurv.del_form_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:39:12.450529+00:00
-- url     : https://prove2.me/theorems/64918268-3e1e-410c-9723-ae08bf56fe67
-- title:
--   Interp Curv: del form const
-- statement:
--   The Interp Curv construction uses the del form const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitian.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdbarFormInterpolatedHermitian.lean#L44-L51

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

theorem GlobalTheory.InterpCurv.del_form_const {H : (ι → ℂ) → Matrix n n ℂ} {z : ι → ℂ} (h : MContDiffAt 1 H z)
    (hu : IsUnit (H z).det) (ξ : ι → ℂ) (v : n → ℂ) :
    del (fun x => form (H x) v v) z ξ = form (H z) (conn H z ξ *ᵥ v) v := by sorry
