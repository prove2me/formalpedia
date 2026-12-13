-- Prove2me | Theorems.hex_7f.hex_58.Thm_QNonlinSingle_lemma_S7
-- name    : QNonlinSingle.lemma_S7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:48.198969+00:00
-- url     : https://prove2.me/theorems/7f58a94b-e260-5421-9ed0-d867039ade1c
-- title:
--   Lemma S7 — |tr(Oρ^k)| ≤ √tr(O²), |tr(O²ρ^k)| ≤ tr(O²), |tr(Oρ^kOρ^l)| ≤ tr(O²)
-- statement:
--   For integers $k,l\ge1$, a state $\rho$ and a Hermitian $O$: $|\operatorname{tr}(O\rho^k)|\le\sqrt{\operatorname{tr}(O^2)}$, $|\operatorname{tr}(O^2\rho^k)|\le\operatorname{tr}(O^2)$ and $|\operatorname{tr}(O\rho^kO\rho^l)|\le\operatorname{tr}(O^2)$ (moduli of the complex traces).
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
-- source:
--   arXiv:2605.09958v2, Lemma S7, SM p. 11 (PDF 21)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S7, SM p. 11 (PDF 21): for integers `k, l ≥ 1`, a state `ρ` and
a Hermitian `O`: `|tr(Oρ^k)| ≤ √tr(O²)`, `|tr(O²ρ^k)| ≤ tr(O²)`, `|tr(Oρ^kOρ^l)| ≤ tr(O²)`. -/
theorem lemma_S7 (n k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hρ : IsDensity ρ) (hO : O.IsHermitian) :
    ‖(O * ρ ^ k).trace‖ ≤ Real.sqrt (O * O).trace.re ∧
      ‖(O * O * ρ ^ k).trace‖ ≤ (O * O).trace.re ∧
      ‖(O * ρ ^ k * O * ρ ^ l).trace‖ ≤ (O * O).trace.re := by sorry

end QNonlinSingle
