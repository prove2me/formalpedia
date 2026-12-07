-- Prove2me | Theorems.hex_aa.hex_d2.Thm_GlobalTheory_LieIndex_detSpan_mono
-- name    : GlobalTheory.LieIndex.detSpan_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:07:54.275396+00:00
-- url     : https://prove2.me/theorems/aad2c187-3fc7-5892-8c0f-c477b8c6b069
-- title:
--   Lie Index: det Span mono
-- statement:
--   The Lie Index construction uses the det Span mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L78-L79

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_c8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingValuationNorm
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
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
open NumberField IsDedekindDomain GlobalTheory.FlatCM
open GlobalTheory GlobalTheory.LieIndex
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.LieIndex.detSpan_mono (m : ℕ) {L N : Submodule (𝓞 K) V} (h : N ≤ L) : detSpan K m N ≤ detSpan K m L := by sorry
