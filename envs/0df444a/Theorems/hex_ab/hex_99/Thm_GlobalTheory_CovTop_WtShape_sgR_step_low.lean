-- Prove2me | Theorems.hex_ab.hex_99.Thm_GlobalTheory_CovTop_WtShape_sgR_step_low
-- name    : GlobalTheory.CovTop.WtShape.sgR_step_low
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T21:38:15.637564+00:00
-- url     : https://prove2.me/theorems/ab9982e1-75a1-5b0b-94dd-c680b36bdb79
-- title:
--   Wt Shape: sg R step low
-- statement:
--   The Wt Shape construction uses the sg R step low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterPrecisionLeLengthAndRank.lean#L412-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterPrecisionLeLengthAndRank.lean#L412-L421

import Mathlib
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_fa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorCast
import Definitions.hex_41.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterPrecisionLeLengthAndRank
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.WtShape

theorem GlobalTheory.CovTop.WtShape.sgR_step_low (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (τ : D.what₂.Tau) (i : ℕ) (hlo : D.R.k - 1 ≤ i)
    (hi : i + 1 < D.R.r) : LevelStarExponents.h0 L ≤ sgR D τ i - sgR D τ (i + 1) := by sorry
