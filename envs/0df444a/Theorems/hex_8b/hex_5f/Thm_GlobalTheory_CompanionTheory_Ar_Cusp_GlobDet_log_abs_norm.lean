-- Prove2me | Theorems.hex_8b.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_GlobDet_log_abs_norm
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet.log_abs_norm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:13:58.349842+00:00
-- url     : https://prove2.me/theorems/8b5f23e8-2f4e-536e-9903-5d4299d2a9b7
-- title:
--   Glob Det: log abs norm
-- statement:
--   The Glob Det construction uses the log abs norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GlobalIndexFrameLogNorm.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GlobalIndexFrameLogNorm.lean#L56-L67

import Mathlib
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_33.hex_81.Def_ReciprocityTheory_SemistableReduction_SemiDegBB
import Definitions.hex_75.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalIndexFrameLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet
variable {L : Type} [Field L] [NumberField L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.GlobDet.log_abs_norm (x : 𝓞 L) (hx : x ≠ 0) :
    Real.log ((|Algebra.norm ℤ x| : ℤ) : ℝ) = ∑ σ : L →+* ℂ, Real.log ‖σ (algebraMap (𝓞 L) L x)‖ := by sorry
