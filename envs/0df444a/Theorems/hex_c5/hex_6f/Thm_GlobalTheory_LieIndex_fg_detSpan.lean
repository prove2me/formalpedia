-- Prove2me | Theorems.hex_c5.hex_6f.Thm_GlobalTheory_LieIndex_fg_detSpan
-- name    : GlobalTheory.LieIndex.fg_detSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:06:00.333789+00:00
-- url     : https://prove2.me/theorems/c56f0bf4-0c71-5eb0-a37e-c7ce6da94db4
-- title:
--   Lie Index: fg det Span
-- statement:
--   The Lie Index construction uses the fg det Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearMemSpan.lean#L81-L89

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

theorem GlobalTheory.LieIndex.fg_detSpan (m : ℕ) {L : Submodule (𝓞 K) V} (h : L.FG) : (detSpan K m L).FG := by sorry
