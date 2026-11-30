-- Prove2me | Theorems.hex_77.hex_31.Thm_GlobalTheory_FlatKernel_per_flatOf
-- name    : GlobalTheory.FlatKernel.per_flatOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:33:31.979903+00:00
-- url     : https://prove2.me/theorems/7731ed6c-c4a2-5bfb-b533-9b6a47bf2579
-- title:
--   Flat Kernel: per flat Of
-- statement:
--   The Flat Kernel construction uses the per flat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontal.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontal.lean#L34-L45

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatKernel
variable {g : ℕ}

theorem GlobalTheory.FlatKernel.per_flatOf {τ : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (τ.map Complex.im).det)
    (z : Fin g → ℂ) : per τ (flatOf τ z) = z := by sorry
