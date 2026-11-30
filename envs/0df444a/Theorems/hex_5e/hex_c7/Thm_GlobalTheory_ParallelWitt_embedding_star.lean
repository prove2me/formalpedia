-- Prove2me | Theorems.hex_5e.hex_c7.Thm_GlobalTheory_ParallelWitt_embedding_star
-- name    : GlobalTheory.ParallelWitt.embedding_star
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:14:37.171798+00:00
-- url     : https://prove2.me/theorems/5ec7da0e-3662-5bb3-a44c-6a481c3af5d4
-- title:
--   Parallel Witt: embedding star
-- statement:
--   The Parallel Witt construction uses the embedding star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIdxOfParallelSig.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIdxOfParallelSig.lean#L17-L18

import Mathlib
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_WittIndexParallel
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_2b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIdxOfParallelSig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.ParallelWitt
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing

theorem GlobalTheory.ParallelWitt.embedding_star (τ : E →+* ℂ) (a : E) : τ (star a) = star (τ a) := by sorry
