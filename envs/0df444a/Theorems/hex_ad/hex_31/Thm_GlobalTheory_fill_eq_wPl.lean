-- Prove2me | Theorems.hex_ad.hex_31.Thm_GlobalTheory_fill_eq_wPl
-- name    : GlobalTheory.fill_eq_wPl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:34:35.144104+00:00
-- url     : https://prove2.me/theorems/ad31c693-6948-5dcf-9e3d-5d1c01d61af2
-- title:
--   Global Theory: fill eq w Pl
-- statement:
--   The Global Theory construction uses the fill eq w Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyPlacesOfRecord.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyPlacesOfRecord.lean#L16-L24

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyPlacesOfRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory

theorem GlobalTheory.fill_eq_wPl : ∀ {eps : ℝ} (Fm : FamP eps), ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x,
    ∀ j < (Fm.D x i).R.m, ∀ (z : Bool × HH (Fm.D x i)),
      fill (Fm.Gx x i) (bL (Fm.L x i)) (j + 1) z = wPl (Fm.D x i) (j + 1) z := by sorry
