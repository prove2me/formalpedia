-- Prove2me | Theorems.hex_6d.hex_25.Thm_GlobalTheory_FracAlgDedekind_ringKrullDim_le_of_isIntegral
-- name    : GlobalTheory.FracAlgDedekind.ringKrullDim_le_of_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:29.488868+00:00
-- url     : https://prove2.me/theorems/6d252823-904e-4512-a6d2-cebd50f666b5
-- title:
--   Frac Alg Dedekind: ring Krull Dim le of is Integral
-- statement:
--   The Frac Alg Dedekind construction uses the ring Krull Dim le of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean#L9-L23

import Mathlib
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgebraicRatFuncFractionRingDedekind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FracAlgDedekind
open Order

theorem GlobalTheory.FracAlgDedekind.ringKrullDim_le_of_isIntegral {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [Algebra.IsIntegral A R] (h : Function.Injective (algebraMap A R)) :
    ringKrullDim A ≤ ringKrullDim R := by sorry
