-- Prove2me | Theorems.hex_4e.hex_c3.Thm_GlobalTheory_CurveCompletion_residue_exists
-- name    : GlobalTheory.CurveCompletion.residue_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:43:46.416523+00:00
-- url     : https://prove2.me/theorems/4ec368ad-0616-512a-ad03-bd48f8169c7f
-- title:
--   Curve Completion: residue exists
-- statement:
--   The Curve Completion construction uses the residue exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowerSeriesCompletionEmbedding.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowerSeriesCompletionEmbedding.lean#L9-L18

import Mathlib
import Definitions.hex_36.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsBis
import Definitions.hex_6b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Target
import Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowLeSpanPowSup
import Definitions.hex_06.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CurveCompletion

theorem GlobalTheory.CurveCompletion.residue_exists (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) (hQ : Q.IsMaximal) (c : A) :
    ∃ a : k, c - algebraMap k A a ∈ Q := by sorry
