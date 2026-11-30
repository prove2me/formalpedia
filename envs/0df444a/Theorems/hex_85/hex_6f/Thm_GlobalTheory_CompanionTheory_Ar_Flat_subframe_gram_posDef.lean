-- Prove2me | Theorems.hex_85.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_subframe_gram_posDef
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.subframe_gram_posDef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:53:26.338067+00:00
-- url     : https://prove2.me/theorems/856f5cd7-7b10-4d35-ba33-650be2d26079
-- title:
--   Flat: subframe gram pos Def
-- statement:
--   The Flat construction uses the subframe gram pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SubframeDetLogGrowth.lean#L94-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SubframeDetLogGrowth.lean#L94-L111

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
import Definitions.hex_b4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SubframeDetLogGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open scoped ComplexOrder MatrixOrder
variable {g k : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.subframe_gram_posDef (F : Matrix (Fin g) (Fin k) ℂ) (h : F.rank = k) :
    ((F.map star)ᴴ * F.map star).PosDef := by sorry
