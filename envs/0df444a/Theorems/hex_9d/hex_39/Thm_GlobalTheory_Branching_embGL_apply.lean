-- Prove2me | Theorems.hex_9d.hex_39.Thm_GlobalTheory_Branching_embGL_apply
-- name    : GlobalTheory.Branching.embGL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:32:00.147387+00:00
-- url     : https://prove2.me/theorems/9d399792-a97e-4a8c-9a91-9ecc098ddd32
-- title:
--   Branching: emb GL apply
-- statement:
--   The Branching construction uses the emb GL apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/FiniteIntertwining.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/FiniteIntertwining.lean#L64-L80

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
noncomputable section
open GlobalTheory GlobalTheory.Branching

theorem GlobalTheory.Branching.embGL_apply (R : Type) [CommRing R] {n N : ℕ} (h : n + 1 = N) (g : GL (Fin n) R) (a b : Fin N) :
    (embGL R n N h g : Matrix (Fin N) (Fin N) R) a b =
      if hab : a.val < n ∧ b.val < n then (g : Matrix (Fin n) (Fin n) R) ⟨a.val, hab.1⟩ ⟨b.val, hab.2⟩
      else if a = b then 1 else 0 := by sorry
