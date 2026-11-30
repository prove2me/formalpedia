-- Prove2me | Theorems.hex_ae.hex_7d.Thm_GlobalTheory_InterpDiff_form_conn_mulVec
-- name    : GlobalTheory.InterpDiff.form_conn_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:41:38.689662+00:00
-- url     : https://prove2.me/theorems/ae7d52ce-0fe5-4d5b-9dcf-a8ef3d4ece45
-- title:
--   Interp Diff: form conn mul Vec
-- statement:
--   The Interp Diff construction uses the form conn mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedConnectionDifference.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterpolatedConnectionDifference.lean#L29-L33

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

theorem GlobalTheory.InterpDiff.form_conn_mulVec {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    {K : (ι → ℂ) → Matrix n n ℂ} {z : ι → ℂ} (hu : IsUnit (K z).det) (ξ : ι → ℂ) (v w : n → ℂ) :
    form (K z) (conn K z ξ *ᵥ v) w = form (mdel K z ξ) v w := by sorry
