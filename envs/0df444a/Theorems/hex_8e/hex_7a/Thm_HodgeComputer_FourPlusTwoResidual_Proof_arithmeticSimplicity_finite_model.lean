-- Prove2me | Theorems.hex_8e.hex_7a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_arithmeticSimplicity_finite_model
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.arithmeticSimplicity_finite_model
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:04:13.558484+00:00
-- url     : https://prove2.me/theorems/8e7aad5f-487c-5b89-b9f8-a58329e6ba2f
-- title:
--   HodgeComputer lemma: arithmeticSimplicity finite model
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.arithmeticSimplicity_finite_model` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptArithmeticSimplicity.lean

import Definitions.hex_c2.hex_bf.Def_HodgeComputerFPT_ArithmeticSimplicity_Spread

open MvPolynomial Matrix FptMonomials FptStrictGrowth FptSymbols FptFermatPcurv FptJacobianFrame FptArithmeticSimplicity

universe u v u1 u2 u3 u4

theorem HodgeComputer.FourPlusTwoResidual.Proof.arithmeticSimplicity_finite_model
    {K : Type u} [Field K] [CharZero K]
    {s : Type u1} {κ : Type u2} {m : Type u3} {n : Type u4}
    [Fintype s] [Fintype κ] [Fintype m] [Fintype n]
    (d : MvPolynomial (Fin 44) K) (P : Matrix Label s (Localization.Away d))
    (B : Fin 44 → Matrix Label Label (Localization.Away d))
    (C : Fin 44 → Matrix s s (Localization.Away d))
    (hP : ∀ e, P.map (parameterPartial d e) = P * C e - B e * P)
    (hB : ∀ e v, vectorRealize (openEquation d)
      (fun i => parameterPartial d e (v i) + (B e).mulVec v i) =
        connection (parameterPartial d e) (openEquation d) (vectorRealize (openEquation d) v))
    (M : κ → Matrix m n K) :
    ∃ S : Subalgebra ℤ K, Algebra.FiniteType ℤ S ∧
      ∃ (dS : MvPolynomial (Fin 44) S) (hdS : MvPolynomial.map S.val.toRingHom dS = d)
        (PS : Matrix Label s (Localization.Away dS))
        (BS : Fin 44 → Matrix Label Label (Localization.Away dS))
        (CS : Fin 44 → Matrix s s (Localization.Away dS)),
        PS.map (coefficientOpenMap S.val.toRingHom dS d hdS) = P ∧
        (∀ e, (BS e).map (coefficientOpenMap S.val.toRingHom dS d hdS) = B e) ∧
        (∀ e, (CS e).map (coefficientOpenMap S.val.toRingHom dS d hdS) = C e) ∧
        (∀ e, PS.map (parameterPartial dS e) = PS * CS e - BS e * PS) ∧
        ∃ wS : Fin 44 × Label → RelationWitness (Localization.Away dS),
          (∀ e j, relationMap (openEquation dS) (wS (e, j)) =
            connectionDefect (parameterPartial dS e) (openEquation dS) (BS e) j) ∧
          ∃ Q : κ → Matrix m n S,
            (∀ i, (Q i).map S.val.toRingHom = M i) ∧
            ∃ bad : Finset Nat.Primes, ∀ p : Nat.Primes, p ∉ bad →
              ∀ (L : Type v) [Field L] [IsAlgClosed L] [CharP L (p : ℕ)],
                ∃ ρ : S →+* L, ∀ i, ((Q i).map ρ).rank = (M i).rank := by
  sorry
