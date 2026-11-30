-- Prove2me | Theorems.hex_98.hex_be.Thm_P2M_GlobalTheory_CompanionTheory_NullFr_CoverStep_mul_gD_apply__51d482f0b6e8
-- name    : P2M_GlobalTheory_CompanionTheory_NullFr_CoverStep_mul_gD_apply__51d482f0b6e8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:28.076809+00:00
-- url     : https://prove2.me/theorems/98be198c-e4d5-5679-a243-28eb3fd88b2f
-- title:
--   P2 M Global Theory Companion Theory Null Fr Cover Step mul g D apply  51d482f0b6e8: P2 M Global Theory Companion Theory Null Fr Cover Step mul g D apply  51d482f0b6e8
-- statement:
--   The P2 M Global Theory Companion Theory Null Fr Cover Step mul g D apply  51d482f0b6e8 construction uses the P2 M Global Theory Companion Theory Null Fr Cover Step mul g D apply  51d482f0b6e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointEqTranslate.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointEqTranslate.lean#L42-L48

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_d7.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointEqTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.CoverStep
variable {A : Type} [CommRing A] {a r t : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_NullFr_CoverStep_mul_gD_apply__51d482f0b6e8 {m : ℕ} (M : Fx A m t) (i : Fin t) (u : A) (p : Fin m) (j : Fin t) :
    (M * gD i u) p j = if j = i then u * M p i else M p j := by sorry

alias «GlobalTheory».«CompanionTheory».«NullFr».«CoverStep».«mul_gD_apply'» := P2M_GlobalTheory_CompanionTheory_NullFr_CoverStep_mul_gD_apply__51d482f0b6e8
