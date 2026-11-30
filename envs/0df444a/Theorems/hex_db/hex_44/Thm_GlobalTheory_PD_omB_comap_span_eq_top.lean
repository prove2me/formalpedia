-- Prove2me | Theorems.hex_db.hex_44.Thm_GlobalTheory_PD_omB_comap_span_eq_top
-- name    : GlobalTheory.PD.omB_comap_span_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:18.389132+00:00
-- url     : https://prove2.me/theorems/db4431ca-6710-592c-a9f4-d47fa62181f1
-- title:
--   PD: om B comap span eq top
-- statement:
--   The PD construction uses the om B comap span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraComapSpanEqTop.lean#L48-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KahlerFormsOverSubalgebraComapSpanEqTop.lean#L48-L91

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_77.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraComapSpanEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD
open KSpan

theorem GlobalTheory.PD.omB_comap_span_eq_top : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (B : Subalgebra k K) [IsFractionRing B K] (p : ℕ) (W : Type) [AddCommGroup W] [Module K W] [Module k W] [IsScalarTower k K W] (e : W →ₗ[K] DR k K), Function.Injective e → LinearMap.range e = ⋀[K]^p Ω[K⁄k] → Submodule.span K ((omB k K B p).comap (e.restrictScalars k) : Set W) = ⊤ := by sorry
