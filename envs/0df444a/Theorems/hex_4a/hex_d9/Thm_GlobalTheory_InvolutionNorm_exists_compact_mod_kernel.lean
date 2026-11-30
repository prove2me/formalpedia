-- Prove2me | Theorems.hex_4a.hex_d9.Thm_GlobalTheory_InvolutionNorm_exists_compact_mod_kernel
-- name    : GlobalTheory.InvolutionNorm.exists_compact_mod_kernel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:09:12.603333+00:00
-- url     : https://prove2.me/theorems/4ad91382-ff24-5b1b-bd71-31619a6905e5
-- title:
--   Involution Norm: exists compact mod kernel
-- statement:
--   The Involution Norm construction uses the exists compact mod kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactModNormOneKernelInvolution.lean#L7-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactModNormOneKernelInvolution.lean#L7-L57

import Mathlib
import Definitions.hex_b7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHermitianOrbitSumFixedLengthLtTop
import Definitions.hex_1b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactModNormOneKernelInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.InvolutionNorm

theorem GlobalTheory.InvolutionNorm.exists_compact_mod_kernel : ∀ (Z : Type) [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [LocallyCompactSpace Z] [SigmaCompactSpace Z] [T2Space Z], (∀ a b : Z, a * b = b * a) → ∀ τ : Z →* Z, Continuous τ → (∀ z, τ (τ z) = z) → (∃ W ∈ nhds (1 : Z), ∀ s ∈ W, τ s = s → ∃ r : Z, τ r = r ∧ r * r = s) → ∀ D : Set Z, IsCompact D → ∃ B : Set Z, IsCompact B ∧ ∀ z : Z, τ z * z ∈ D → ∃ t : Z, τ t * t = 1 ∧ ∃ b ∈ B, z = t * b := by sorry
