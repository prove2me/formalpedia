-- Prove2me | Theorems.hex_5f.hex_33.Thm_P06_SelectedSlotBitVectorWitness
-- name    : P06_SelectedSlotBitVectorWitness
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T17:35:00.016356+00:00
-- url     : https://prove2.me/theorems/5f33f190-796d-59ef-b63c-7a8e00337d81
-- title:
--   Binary-coordinate selected-slot counterwitness
-- statement:
--   Given a nonzero Boolean selected-slot residual of total degree D with m remaining variables, there is an m by r array of binary coordinates, where r=1+ceil(log₂(D+1)), whose decoding via a chosen F₂-basis of the published binary Galois extension makes the residual evaluate nonzero. No ordinary repair in the displayed selected Boolean slots exists over that extension. The basis is noncomputable; no efficient decoder, field representation, verifier, or complexity classification is claimed.
-- source:
--   Finite-basis encoding of the public explicit-field selected-slot counterwitness.

import Definitions.hex_31.hex_94.Def_P06_BitVectorWitnessModel
open P06ExplicitWitnessField P06BitVectorWitness

theorem P06_SelectedSlotBitVectorWitness {k m : Nat}
    (p : MvPolynomial (Fin k) (MvPolynomial (Fin m) (ZMod 2)))
    (a : Fin k → Bool) (hres : evalBooleanProof a p ≠ 0) :
    let D := (evalBooleanProof a p).totalDegree
    let K := WitnessField D
    let f := algebraMap (ZMod 2) K
    ∃ bits : Fin m → Fin (extensionDegree D) → Fin 2,
      MvPolynomial.eval (fun j => decodeBits D (bits j))
        (evalBooleanProof a (MvPolynomial.map (MvPolynomial.map f) p)) ≠ 0 ∧
      ¬ ∃ repair : MvPolynomial (Fin k)
          (MvPolynomial (Fin k) (MvPolynomial (Fin m) K)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair =
                MvPolynomial.map (MvPolynomial.map f) p := by sorry
