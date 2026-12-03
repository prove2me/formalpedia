-- Prove2me | Theorems.hex_bc.hex_e5.Thm_HodgeComputer_FourPlusTwoResidual_Proof_nonempty_frameKernel_ne_bot_of_exists_biEigen
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.nonempty_frameKernel_ne_bot_of_exists_biEigen
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:06:09.370168+00:00
-- url     : https://prove2.me/theorems/bce5389b-7ae5-53eb-a966-e520396bfcf7
-- title:
--   HodgeComputer lemma: nonempty frameKernel ne bot of exists biEigen
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.nonempty_frameKernel_ne_bot_of_exists_biEigen` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNonempty.lean

import Definitions.hex_b1.hex_30.Def_HodgeComputerFPT_DerivedBridge_HC
import Definitions.hex_5c.hex_33.Def_HodgeComputerFPT_NonemptyFrac_Core
import Definitions.hex_87.hex_08.Def_HodgeComputerFPT_GriffithsSurjAPI

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptCyclicHomotopy FptGriffithsSurj
open FptNonemptyFrac FptSymbols

theorem HodgeComputer.FourPlusTwoResidual.Proof.nonempty_frameKernel_ne_bot_of_exists_biEigen
    {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous 6) (hH_ne : H ≠ 0)
    (hS : SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hσH : sigmaP3Poly L H = H)
    (hB6 : ∀ P : Poly4 L, P.IsHomogeneous 6 → sigmaP3Poly L P = -P →
      P ∈ Submodule.span L (Set.range fun i : Fin 32 => FptMonomials.mon L (FptMonomials.B6 i)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars L)
    (hB12 : ∀ P : Poly4 L, P.IsHomogeneous 12 → sigmaP3Poly L P = -P →
      P ∈ Submodule.span L (Set.range fun j : Fin 16 => FptMonomials.mon L (FptMonomials.B12 j)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars L)
    (U : (CyclicThreefold L H hH).Opens) (hle : U ≤ openTH hH)
    [IsAffine U.toScheme] [U.toScheme.IsSeparated]
    (hU : Nonempty (FinAffineCover U.toScheme))
    (j₀ : U.toScheme ⟶ (openTH hH).toScheme)
    (hj₀_ι : j₀ ≫ (openTH hH).ι = U.ι)
    (hj₀ : j₀ ≫ sTH hH = U.ι ≫ sT L H hH)
    (ψ : Sec (sT L H hH) U →ₐ[L] CubicExt (ιFrac L H))
    (hmk : ∀ (n : ℕ) (x : CubicExt H) (hx : x ∈ cyclicGrading L H (n • 6)),
      let _ : GradedRing (cyclicGrading L H) := cyclicGradedRing L H hH
      ψ (secRes (sT L H hH) hle
          (secEquivOfEq (sT L H hH) (openTH_eq_basicOpen hH).symm
            (projBasicOpenSecEquiv (tkZeroEquiv L H)
              ((ofBaseGraded L H).map_mem (mem_P3Grad_of_isHomog L hH)) (by omega)
              (HomogeneousLocalization.Away.mk (cyclicGrading L H)
                ((ofBaseGraded L H).map_mem (mem_P3Grad_of_isHomog L hH)) n x hx)))) =
        ⟨(ιFrac L H)⁻¹ ^ n * ιFrac L x.p0,
         (ιFrac L H)⁻¹ ^ n * ιFrac L x.p1,
         (ιFrac L H)⁻¹ ^ n * ιFrac L x.p2⟩)
    (w : H_dR_cyclic_zeta hH ζ hζ 3)
    (hw_ne : w ≠ 0)
    (hw_σ : FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
      (sigmaTK_comp_sT L H hH hσH)
      (tkHasFinAffineCover L H hH) (tkHasFinAffineCover L H hH) 3 w.1 =
      FptDerivedBridge.negHC (c := @Field.toCommRing L _) w.1)
    (hw_U : FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
      (f := j₀ ≫ (openTH hH).ι) (sX := U.ι ≫ sT L H hH)
      (by rw [Category.assoc]; exact hj₀) hU (tkHasFinAffineCover L H hH) 3 w.1 =
      FptDerivedBridge.zeroHC (c := @Field.toCommRing L _)) :
    frameKernel H hH_ne ≠ ⊥ := by
  sorry
