-- Prove2me | Theorems.hex_4e.hex_a5.Thm_HodgeComputer_FourPlusTwoResidual_Proof_nonemptyFrac_twistedDivRange
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.nonemptyFrac_twistedDivRange
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:04:39.086757+00:00
-- url     : https://prove2.me/theorems/4ea55aeb-5a17-5453-af43-12f6ab6ed17b
-- title:
--   HodgeComputer lemma: nonemptyFrac twistedDivRange
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.nonemptyFrac_twistedDivRange` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNonemptyFrac.lean

import Definitions.hex_5c.hex_33.Def_HodgeComputerFPT_NonemptyFrac_Core

open HodgeComputer.CechDeRham FptCyclicHomotopy FptSymbols FptNonemptyFrac

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.nonemptyFrac_twistedDivRange {L : Type u} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hH_ne : H ≠ 0)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (α : deRhamModule L (Frac4 L) 3)
    (η : deRhamModule L (CubicExt (ιFrac L H)) 2)
    (hη : CubicExt.uElem (h := ιFrac L H) •
        deRhamMap (CubicExt.ofBase (K := L) (h := ιFrac L H)) 3 α =
      deRhamDiff L (CubicExt (ιFrac L H)) 2 η) :
    (ιFrac L H) ^ 2 * topCoeffF L (kappaF H α.1) ∈ twistedDivRange H := by
  sorry
