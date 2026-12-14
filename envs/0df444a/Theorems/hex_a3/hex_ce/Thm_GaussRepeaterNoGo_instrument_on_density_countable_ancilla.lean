-- Prove2me | Theorems.hex_a3.hex_ce.Thm_GaussRepeaterNoGo_instrument_on_density_countable_ancilla
-- name    : GaussRepeaterNoGo.instrument_on_density_countable_ancilla
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:25:16.264065+00:00
-- url     : https://prove2.me/theorems/a3cea5a7-f466-558d-b53c-f12d56d96030
-- title:
--   An instrument sends a density with countable reference to positive trace-class branches
-- statement:
--   Applying a normalized continuous-record instrument to half of a joint density with a countable reference gives positive trace-class output for almost every record. The integrated output trace equals one.
-- source:
--   https://arxiv.org/html/2606.05097v2, proof of Theorem 1 and the bipartite Gaussian probe

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsDensity State IsTraceClassChannel tensorApply)

namespace GaussRepeaterNoGo

theorem instrument_on_density_countable_ancilla {Ω I J A : Type} [MeasureSpace Ω]
    [Countable J] [Countable A] {T : Ω → Matrix I I ℂ → Matrix J J ℂ}
    (hT : IsInstrument T) (ρ : State (I × A)) :
    (∀ᵐ x, IsTraceClass (tensorApply (T x) ρ.coefficients) ∧
      IsPosOp (tensorApply (T x) ρ.coefficients)) ∧
    (∫⁻ x, ENNReal.ofReal (∑' p : J × A, (tensorApply (T x) ρ.coefficients p p).re)) = 1 := by sorry

end GaussRepeaterNoGo
