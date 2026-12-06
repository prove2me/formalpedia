-- Prove2me | Theorems.hex_59.hex_f2.Thm_ssc_d1_hermite_scaled_subset
-- name    : ssc_d1_hermite_scaled_subset
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:34.631304+00:00
-- url     : https://prove2.me/theorems/59f26f85-1402-5d6b-999a-464ff6ae8826
-- title:
--   A fixed denominator for each integer Hermite subtotal
-- statement:
--   For every subset of the actual Hermite terms, its common-denominator integer subtotal is the rational partial sum multiplied by the fixed positive denominator, and is exactly its scaled numerator.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, exact Hermite recombination. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_8c.hex_3f.Def_SscIntegerRecovery

open Ssc Ssc.D1 Ssc.D1.RationalJet

theorem ssc_d1_hermite_scaled_subset {a : ℕ} (b : Grid a) (u M p : ℕ) (data : ∀ t : Grid a, ℕ → ZMod (2^nodePrecision u M p t))
    (A : Finset (Grid a × Fin (((3*M+u-1)/u)*u))) :
    let D := sharedDen a u M
    let v := A.sum (fun x => gridTerm b u M p data x.1 x.2.val)
    (subtotal b u M p data A:ℚ)=v*D ∧ subtotal b u M p data A=scaled D v := by sorry
