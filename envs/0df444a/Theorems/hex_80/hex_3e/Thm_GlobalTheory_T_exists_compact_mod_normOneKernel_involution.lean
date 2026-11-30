-- Prove2me | Theorems.hex_80.hex_3e.Thm_GlobalTheory_T_exists_compact_mod_normOneKernel_involution
-- name    : GlobalTheory.T.exists_compact_mod_normOneKernel_involution
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:34:12.556537+00:00
-- url     : https://prove2.me/theorems/803e2a7d-8532-4393-a547-5a207bbcb849
-- title:
--   T: exists compact mod norm One Kernel involution
-- statement:
--   The T construction uses the exists compact mod norm One Kernel involution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactModNormOneKernelInvolutionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactModNormOneKernelInvolutionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactModNormOneKernelInvolution
import Mathlib
import Definitions.hex_b7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHermitianOrbitSumFixedLengthLtTop
import Definitions.hex_4b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactModNormOneKernelInvolutionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_compact_mod_normOneKernel_involution : ∀ (Z : Type) [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [LocallyCompactSpace Z] [SigmaCompactSpace Z] [T2Space Z], (∀ a b : Z, a * b = b * a) → ∀ τ : Z →* Z, Continuous τ → (∀ z, τ (τ z) = z) → (∃ W ∈ nhds (1 : Z), ∀ s ∈ W, τ s = s → ∃ r : Z, τ r = r ∧ r * r = s) → ∀ D : Set Z, IsCompact D → ∃ B : Set Z, IsCompact B ∧ ∀ z : Z, τ z * z ∈ D → ∃ t : Z, τ t * t = 1 ∧ ∃ b ∈ B, z = t * b := by sorry
