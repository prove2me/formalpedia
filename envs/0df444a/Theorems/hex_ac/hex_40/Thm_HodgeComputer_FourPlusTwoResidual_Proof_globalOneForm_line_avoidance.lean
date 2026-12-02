-- Prove2me | Theorems.hex_ac.hex_40.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_line_avoidance
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_line_avoidance
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T15:59:06.667154+00:00
-- url     : https://prove2.me/theorems/ac401dfa-2702-59e6-9ca2-938d4fdc81cf
-- title:
--   HodgeComputer lemma: globalOneForm line avoidance
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_line_avoidance` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_df.hex_3d.Def_HodgeComputerFPT_GlobalOneForm_AlgDefs

open FptGlobalOneForm

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_line_avoidance
    {K D L : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra K D]
    [Field L] [Algebra K L] [Algebra D L] [IsScalarTower K D L] [IsFractionRing D L]
    {F G : MvPolynomial (Fin 4) L}
    (hF : F.IsHomogeneous 2) (hG : G.IsHomogeneous 3) (hF0 : F ≠ 0) (hG0 : G ≠ 0)
    (hrel : IsRelPrime F G) :
    ∃ (M : Matrix (Fin 4) (Fin 4) K), IsUnit M.det ∧
      let F' := linChangeHom (M.map (algebraMap K L)) F
      let G' := linChangeHom (M.map (algebraMap K L)) G
      let I'_L := Ideal.span ({F', G'} : Set (MvPolynomial (Fin 4) L))
      let J'_D := I'_L.comap (MvPolynomial.map (algebraMap D L))
      ∃ (m : ℕ), 3 ≤ m ∧
        (∃ H₂ : MvPolynomial (Fin 4) D, H₂ ∈ J'_D ∧ H₂.IsHomogeneous m ∧
          (∀ e ∈ H₂.support, e 3 = 0) ∧ H₂.coeff (Finsupp.single 2 m) = 1) ∧
        (∃ H₃ : MvPolynomial (Fin 4) D, H₃ ∈ J'_D ∧ H₃.IsHomogeneous m ∧
          (∀ e ∈ H₃.support, e 2 = 0) ∧ H₃.coeff (Finsupp.single 3 m) = 1) := by
  sorry
