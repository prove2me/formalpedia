-- Prove2me | Theorems.hex_a9.hex_8e.Thm_P06_SelectedSlotF2GaloisCounterwitness
-- name    : P06_SelectedSlotF2GaloisCounterwitness
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T14:23:39.271925+00:00
-- url     : https://prove2.me/theorems/a98e2e61-56e1-5e75-8ca0-e81229f408db
-- title:
--   Fixed Galois-field residual counterwitness over F₂
-- statement:
--   For any nonzero residual over F₂ whose individual variable degrees are at most 2^s, there is a nonzero evaluation after coefficientwise embedding into the specific field GaloisField 2 (s+1), whose cardinality is 2^(s+1). The same witness proves that no ordinary repair polynomial vanishing at the zero selected-slot assignment can specialize to the mapped target under the Boolean relations. This is an existence and finite-field cardinality bridge only: it does not construct an irreducible polynomial in polynomial time, claim an input encoding for the abstract Galois field, or imply coNP membership.
-- source:
--   Specialization of the published P06_SelectedSlotF2BaseChangeCounterwitness theorem (a2609aab-83de-5562-8ef8-2ef1ad6bb8d4), with its arbitrary finite-field proof bridge restated locally; GaloisField.card supplies the fixed cardinality.

import Definitions.hex_d3.hex_c2.Def_P06_GaloisCounterwitnessModel
open MvPolynomial P06GaloisCounterwitness

theorem P06_SelectedSlotF2GaloisCounterwitness {s k m : ℕ}
    (p : MvPolynomial (Fin k) (MvPolynomial (Fin m) (ZMod 2)))
    (a : Fin k → Bool)
    (hres : evalBooleanProof a p ≠ 0)
    (hdeg : ResidualDegreeBound s (evalBooleanProof a p)) :
    ∃ u : Fin m → GaloisField 2 (s + 1),
      MvPolynomial.eval u
        (evalBooleanProof a
          (MvPolynomial.map
            (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 (s + 1)))) p)) ≠ 0 ∧
      ¬ ∃ repair : RepairCandidate k m (GaloisField 2 (s + 1)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin k) (MvPolynomial (Fin m) (GaloisField 2 (s + 1))))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin k) (MvPolynomial (Fin m) (GaloisField 2 (s + 1))))) repair =
                MvPolynomial.map
                  (MvPolynomial.map (algebraMap (ZMod 2) (GaloisField 2 (s + 1)))) p := by sorry
