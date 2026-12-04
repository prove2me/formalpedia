-- Prove2me | Theorems.hex_9c.hex_a2.Thm_GlobalTheory_PsCo_Pc3_ReproPf_gram_injective
-- name    : GlobalTheory.PsCo.Pc3.ReproPf.gram_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:20:52.28131+00:00
-- url     : https://prove2.me/theorems/9ca224ad-905c-58f0-a58b-cc31ef0f5c39
-- title:
--   Repro Pf: gram injective
-- statement:
--   The Repro Pf construction uses the gram injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReproducingPolynomialValueAtOneMaxCompact.lean#L78-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsReproducingPolynomialValueAtOneMaxCompact.lean#L78-L104

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_c1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReproducingPolynomialValueAtOneMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3 GlobalTheory.PsCo.Pc3.ReproPf
variable {n : ℕ} (ε : Fin n → Bool)

theorem GlobalTheory.PsCo.Pc3.ReproPf.gram_injective (d : ℕ) : Function.Injective (gram ε d) := by sorry
