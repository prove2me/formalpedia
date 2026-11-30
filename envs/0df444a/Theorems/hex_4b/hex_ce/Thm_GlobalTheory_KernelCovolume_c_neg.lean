-- Prove2me | Theorems.hex_4b.hex_ce.Thm_GlobalTheory_KernelCovolume_c_neg
-- name    : GlobalTheory.KernelCovolume.c_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:53:20.662716+00:00
-- url     : https://prove2.me/theorems/4bcea0fa-89e1-4aa9-8354-20d09b78f90c
-- title:
--   Kernel Covolume: c neg
-- statement:
--   The Kernel Covolume construction uses the c neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCovolumeKernelOfSplitCentralOneParam.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCovolumeKernelOfSplitCentralOneParam.lean#L11-L12

import Mathlib
import Definitions.hex_e4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeKernelOfSplitCentralOneParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open GlobalTheory GlobalTheory.KernelCovolume
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.KernelCovolume.c_neg {c : ℝ → G} (hca : ∀ x y, c (x + y) = c x * c y) (r : ℝ) : (c r)⁻¹ = c (-r) := by sorry
