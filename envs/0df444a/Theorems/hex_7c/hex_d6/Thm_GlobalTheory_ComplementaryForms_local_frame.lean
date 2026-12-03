-- Prove2me | Theorems.hex_7c.hex_d6.Thm_GlobalTheory_ComplementaryForms_local_frame
-- name    : GlobalTheory.ComplementaryForms.local_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:46:06.353261+00:00
-- url     : https://prove2.me/theorems/7cd6e42a-f78b-58fa-9bc7-ace86c4a215b
-- title:
--   Complementary Forms: local frame
-- statement:
--   The Complementary Forms construction uses the local frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplementaryModuleEqTopFormsOfFiniteCover.lean#L86-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplementaryModuleEqTopFormsOfFiniteCover.lean#L86-L141

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTraceDualLocalizationIffForallRegularFormStatement
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfForallHeightOneLocalizationIntegrallyClosedStatement
import Definitions.hex_08.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalKaehlerDBasisSmoothSubalgebraStatement
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosurePropertiesStatement
import Definitions.hex_05.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryModuleEqTopFormsOfFiniteCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.ComplementaryForms
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential

theorem GlobalTheory.ComplementaryForms.local_frame (k K : Type) [Field k] [Field K] [Algebra k K] (B : Subalgebra k K) (d : ℕ)
    (τ : DR k K →ₗ[K] K) (w : Fin d → Ω[K⁄k]) (hw : τ (ExteriorAlgebra.ιMulti K d w) = 1)
    (f : B) (u' : Fin d → B) (b : Module.Basis (Fin d) K Ω[K⁄k]) (hb : ∀ j, b j = D k K (u' j : K))
    (hc : ∀ (v : B) (j : Fin d), ∃ c : B, (f : K) * b.repr (D k K (v : K)) j = c) :
    τ (ExteriorAlgebra.ιMulti K d (fun j => D k K (u' j : K))) ≠ 0 ∧
    ∀ y ∈ omB k K B d, ∃ c : B,
      (f : K) ^ d * τ y = τ (ExteriorAlgebra.ιMulti K d (fun j => D k K (u' j : K))) * c := by sorry
