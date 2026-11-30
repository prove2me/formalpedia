-- Prove2me | Theorems.hex_4f.hex_72.Thm_GlobalTheory_adjoin_mem_of_away_localization
-- name    : GlobalTheory.adjoin_mem_of_away_localization
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T22:05:31.443108+00:00
-- url     : https://prove2.me/theorems/4f72bbc5-0878-44d0-8fc8-cf7cb0568144
-- title:
--   Global Theory: adjoin mem of away localization
-- statement:
--   The Global Theory construction uses the adjoin mem of away localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulMemAdjoinOfLocalizationAway.lean#L4-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulMemAdjoinOfLocalizationAway.lean#L4-L46

import Mathlib
import Definitions.hex_3a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemAdjoinOfLocalizationAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Algebra

theorem GlobalTheory.adjoin_mem_of_away_localization {R A R' A' : Type} [CommRing R] [CommRing A] [CommRing R'] [CommRing A'] [Algebra R A] [Algebra R R'] [Algebra R' A'] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A'] [IsScalarTower R R' A'] (g : R) [IsLocalization.Away g R'] [IsLocalization.Away (algebraMap R A g) A'] (T : Set A) (b : A)
    (hb : algebraMap A A' b ∈ Algebra.adjoin R' (algebraMap A A' '' T)) :
    ∃ m : ℕ, algebraMap R A g ^ m * b ∈ Algebra.adjoin R T := by sorry
