-- Prove2me | Theorems.hex_bf.hex_b1.Thm_GlobalTheory_MeanDual_LatticeDual_pairing_rational
-- name    : GlobalTheory.MeanDual.LatticeDual.pairing_rational
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:58:07.959485+00:00
-- url     : https://prove2.me/theorems/bfb1969d-39ec-57ef-8ebc-97ea9256da76
-- title:
--   Lattice Dual: pairing rational
-- statement:
--   The Lattice Dual construction uses the pairing rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFormDualTranslatedLatticeEqInverseTranspose.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceFormDualTranslatedLatticeEqInverseTranspose.lean#L89-L95

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeSmulMem
import Definitions.hex_96.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual GlobalTheory.MeanDual.LatticeDual
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.MeanDual.LatticeDual.pairing_rational (hE : IsTotallyComplex E) {j : ℕ} (x y : Fin j → E) :
    ∑ w : InfinitePlace E,
      ((fun a => w.embedding (x a)) ⬝ᵥ (fun a => w.embedding (y a))).re =
      ((Algebra.trace ℚ E (x ⬝ᵥ y) : ℚ) : ℝ) / 2 := by sorry
