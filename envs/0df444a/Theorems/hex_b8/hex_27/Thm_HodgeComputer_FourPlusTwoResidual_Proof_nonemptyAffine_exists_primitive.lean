-- Prove2me | Theorems.hex_b8.hex_27.Thm_HodgeComputer_FourPlusTwoResidual_Proof_nonemptyAffine_exists_primitive
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.nonemptyAffine_exists_primitive
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:04:22.246235+00:00
-- url     : https://prove2.me/theorems/b827b0dd-18a2-584e-b4f2-59c876cd3d75
-- title:
--   HodgeComputer lemma: nonemptyAffine exists primitive
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.nonemptyAffine_exists_primitive` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNonemptyAffine.lean

import Definitions.hex_f9.hex_33.Def_HodgeComputerFPT_CyclicHomotopyAPI

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptCyclicHomotopy

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.nonemptyAffine_exists_primitive {L : Type u} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : SmoothSextic L H)
    (U : (CyclicThreefold L H hS.isHomog).Opens) (hle : U ≤ openTH hS.isHomog)
    [IsAffine U.toScheme] [U.toScheme.IsSeparated]
    (hU : Nonempty (FinAffineCover U.toScheme))
    (j₀ : U.toScheme ⟶ (openTH hS.isHomog).toScheme)
    (hj₀_ι : j₀ ≫ (openTH hS.isHomog).ι = U.ι)
    (hj₀ : j₀ ≫ sTH hS.isHomog = U.ι ≫ sT L H hS.isHomog)
    (p : ℕ)
    (ω : deRhamModule L (Sec (sT L H hS.isHomog) (openTH hS.isHomog)) (p + 1))
    (hω : (deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog))).d
        (Int.ofNat (p + 1)) ω = 0)
    (hzero : H_dR_pullback hj₀ hU (openTHHasFinAffineCover hS.isHomog) (Int.ofNat (p + 1))
        (openTH_H_dR_equiv hS (Int.ofNat (p + 1))
          ((deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog))).mkH
            (Int.ofNat (p + 1)) ω hω)) = 0) :
    ∃ η : deRhamModule L (Sec (sT L H hS.isHomog) U) p,
      deRhamSecRes (sT L H hS.isHomog) hle (p + 1) ω =
        deRhamDiff L (Sec (sT L H hS.isHomog) U) p η := by
  sorry
