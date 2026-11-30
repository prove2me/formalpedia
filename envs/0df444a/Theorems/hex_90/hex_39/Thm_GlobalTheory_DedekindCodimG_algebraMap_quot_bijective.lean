-- Prove2me | Theorems.hex_90.hex_39.Thm_GlobalTheory_DedekindCodimG_algebraMap_quot_bijective
-- name    : GlobalTheory.DedekindCodimG.algebraMap_quot_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:53:20.432809+00:00
-- url     : https://prove2.me/theorems/9039cb38-1de9-4673-b23e-069e9d6662c6
-- title:
--   Dedekind Codim G: algebra Map quot bijective
-- statement:
--   The Dedekind Codim G construction uses the algebra Map quot bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQuotBijective.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQuotBijective.lean#L10-L18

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

theorem GlobalTheory.DedekindCodimG.algebraMap_quot_bijective (P : Ideal A) [P.IsMaximal] :
    Function.Bijective (algebraMap k (A ⧸ P)) := by sorry
