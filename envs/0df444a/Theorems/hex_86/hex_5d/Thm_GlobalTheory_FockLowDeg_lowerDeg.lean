-- Prove2me | Theorems.hex_86.hex_5d.Thm_GlobalTheory_FockLowDeg_lowerDeg
-- name    : GlobalTheory.FockLowDeg.lowerDeg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:03:45.858054+00:00
-- url     : https://prove2.me/theorems/865dd39d-b126-503d-9c71-247a5773b60c
-- title:
--   Fock Low Deg: lower Deg
-- statement:
--   The Fock Low Deg construction uses the lower Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterComponentDegreeLowerBound.lean#L38-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterComponentDegreeLowerBound.lean#L38-L91

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FockLowDeg
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.FockLowDeg.lowerDeg : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), x - Formalism.BasicNotions.TH.cPair R S = k →
    x + Formalism.BasicNotions.TH.cPair R S = k' → ∀ f ∈ GlobalTheory.KFixIrr.chiOne P Q R S x, f ≠ 0 →
    P * k + Q * k' ≤ f.totalDegree := by sorry
