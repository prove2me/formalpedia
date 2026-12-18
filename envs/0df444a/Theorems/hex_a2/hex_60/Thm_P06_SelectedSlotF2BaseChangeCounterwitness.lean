-- Prove2me | Theorems.hex_a2.hex_60.Thm_P06_SelectedSlotF2BaseChangeCounterwitness
-- name    : P06_SelectedSlotF2BaseChangeCounterwitness
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T12:30:32.306477+00:00
-- url     : https://prove2.me/theorems/a2609aab-83de-5562-8ef8-2ef1ad6bb8d4
-- title:
--   Injective F₂ base change preserves a bounded-degree repair counter-witness
-- statement:
--   For any finite field K, any injective ring homomorphism f : F₂ → K, and any polynomial in k selected variables with coefficients in the m remaining F₂ variables, fix a Boolean assignment to the selected variables. If the resulting F₂ residual is nonzero and has each individual degree below |K|, then coefficientwise base change along f preserves its nonzeroness and preserves its individual degrees. Consequently the mapped residual has a nonzero evaluation at some K-valued assignment, and the mapped target has no ordinary repair that vanishes at the zero source assignment and specializes at the selected Boolean relations Xᵢ²−Xᵢ. The theorem permits k = 0 and m = 0; it claims neither coNP membership nor an algorithm for constructing K.
-- source:
--   P06 selected-slot repair research; injective coefficient base change and finite-field evaluation witness.

import Definitions.hex_3e.hex_12.Def_P06_SelectedSlotF2BaseChangeModel

theorem P06_SelectedSlotF2BaseChangeCounterwitness {K : Type*} [Field K] [Fintype K] {k m : ℕ}
    (f : ZMod 2 →+* K) (hf : Function.Injective f)
    (p : MvPolynomial (Fin k) (MvPolynomial (Fin m) (ZMod 2)))
    (a : Fin k → Bool)
    (hres : evalBooleanProof a p ≠ 0)
    (hdeg : ∀ j : Fin m,
      (evalBooleanProof a p).degreeOf j < Fintype.card K) :
    ∃ u : Fin m → K,
      MvPolynomial.eval u
        (evalBooleanProof a (MvPolynomial.map (MvPolynomial.map f) p)) ≠ 0 ∧
      ¬ ∃ repair : MvPolynomial (Fin k)
          (MvPolynomial (Fin k) (MvPolynomial (Fin m) K)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair =
                MvPolynomial.map (MvPolynomial.map f) p := by sorry
