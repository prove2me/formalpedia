-- Prove2me | Theorems.hex_d1.hex_14.Thm_GlobalTheory_DedekindCodimG_rank_quot_lt
-- name    : GlobalTheory.DedekindCodimG.rank_quot_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:59.929496+00:00
-- url     : https://prove2.me/theorems/d114544c-193c-4446-be55-5aabb03bbb0c
-- title:
--   Dedekind Codim G: rank quot lt
-- statement:
--   The Dedekind Codim G construction uses the rank quot lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQuotBijective.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQuotBijective.lean#L119-L127

import Mathlib
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.DedekindCodimG
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

theorem GlobalTheory.DedekindCodimG.rank_quot_lt (J : Ideal A) (hJ : J ≠ ⊥) : Module.rank k (A ⧸ J) < Cardinal.aleph0 := by sorry
