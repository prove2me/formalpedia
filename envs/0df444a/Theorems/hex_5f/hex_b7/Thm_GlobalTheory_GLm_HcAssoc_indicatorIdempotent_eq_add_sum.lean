-- Prove2me | Theorems.hex_5f.hex_b7.Thm_GlobalTheory_GLm_HcAssoc_indicatorIdempotent_eq_add_sum
-- name    : GlobalTheory.GLm.HcAssoc.indicatorIdempotent_eq_add_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:39:02.72156+00:00
-- url     : https://prove2.me/theorems/5fb7bfe6-3914-4da2-b490-f934cabe3dc8
-- title:
--   Hc Assoc: indicator Idempotent eq add sum
-- statement:
--   The Hc Assoc construction uses the indicator Idempotent eq add sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicProductExtendedByZeroAssoc.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicProductExtendedByZeroAssoc.lean#L131-L135

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.HcAssoc.indicatorIdempotent_eq_add_sum {a b n : ℕ} (hn : n = a + b) :
    cP g a n = ((Fintype.card (Gn g a) : ℂ) * (Fintype.card (Gn g b) : ℂ) * (g : ℂ) ^ (a * b))⁻¹ := by sorry
