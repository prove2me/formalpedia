-- Prove2me | Theorems.hex_d4.hex_bb.Thm_GlobalTheory_PD_IsFinCover_of_charZero
-- name    : GlobalTheory.PD.IsFinCover.of_charZero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:31:39.352321+00:00
-- url     : https://prove2.me/theorems/d4bb2abb-a10d-5af1-a728-28beff139c1d
-- title:
--   Is Fin Cover: of char Zero
-- statement:
--   The Is Fin Cover construction uses the of char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DlogRatioVolumeFormNeZero.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/DlogRatioVolumeFormNeZero.lean#L103-L107

import Mathlib
import Definitions.hex_b6.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CupPair
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneFormMapEqKaehlerDifferentialMap
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open KaehlerDifferential GlobalTheory.CechDR
open GlobalTheory GlobalTheory.PD
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K] {F : Type} [Field F] [Algebra k F] [Algebra F K]
  [IsScalarTower k F K] {d : ℕ} {x : Fin (d + 1) → F}

theorem GlobalTheory.PD.IsFinCover.of_charZero [CharZero F] (pd : IsPd k x) (fin : FiniteDimensional F K)
    (smooth : ∀ i, Algebra.Smooth k (rB k K x {i})) : IsFinCover k K x := by sorry
