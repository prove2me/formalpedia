-- Prove2me | Theorems.hex_82.hex_b3.Thm_GlobalTheory_DedekindCodimG_exists_sub_mem
-- name    : GlobalTheory.DedekindCodimG.exists_sub_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:08.680602+00:00
-- url     : https://prove2.me/theorems/82b3cc5c-3a04-4027-bdd4-5186b46e9122
-- title:
--   Dedekind Codim G: exists sub mem
-- statement:
--   The Dedekind Codim G construction uses the exists sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQuotBijective.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQuotBijective.lean#L30-L36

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

theorem GlobalTheory.DedekindCodimG.exists_sub_mem (P : Ideal A) [P.IsMaximal] (a : A) :
    ∃ c : k, a - algebraMap k A c ∈ P := by sorry
