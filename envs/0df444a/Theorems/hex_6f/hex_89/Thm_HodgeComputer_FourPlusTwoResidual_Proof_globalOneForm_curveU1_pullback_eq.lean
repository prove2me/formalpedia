-- Prove2me | Theorems.hex_6f.hex_89.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_curveU1_pullback_eq
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveU1_pullback_eq
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T19:02:25.108671+00:00
-- url     : https://prove2.me/theorems/6f895e45-76fa-5ae3-bce3-9ccbdaeaeafb
-- title:
--   HodgeComputer lemma: globalOneForm curveU1 pullback eq
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveU1_pullback_eq` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_e9.hex_1d.Def_HodgeComputerFPT_GlobalOneForm_CurveCClass

open FptNormContactSeed FptNormContactMap FptGlobalOneForm CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

theorem HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_curveU1_pullback_eq
    (hC : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveC))
    (hU1 : Nonempty (HodgeComputer.CechDeRham.FinAffineCover curveU1.toScheme))
    (ω₀ : KaehlerDifferential K O0Ring) (ωInf : KaehlerDifferential K OInfRing)
    (hglue : KaehlerDifferential.map K K O0Ring LGamma ω₀ =
      HodgeComputer.CechDeRham.kaehlerMap lGammaAlgEquivInf.symm.toAlgHom (KaehlerDifferential.map K K OInfRing LGammaInf ωInf)) :
    let hI : covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1) = ⊤ := by
      apply Opens.ext; ext z
      change z ∈ HodgeComputer.CechDeRham.opensInter covCurveU1.open_ (![(0 : Fin 1)] : Fin 1 → Fin 1) ↔
        z ∈ (⊤ : curveU1.toScheme.Opens)
      simp [HodgeComputer.CechDeRham.mem_opensInter, covCurveU1]
    let eU1 : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1)) ≃ₐ[K] R1 :=
      (hI ▸ AlgEquiv.refl : HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) (covCurveU1.inter (![(0 : Fin 1)] : Fin 1 → Fin 1)) ≃ₐ[K]
        HodgeComputer.CechDeRham.Sec (curveU1.ι ≫ sC) ⊤).trans secEquivCurveU1Top
    haveI : curveU1.toScheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from curveU1.ι]; infer_instance⟩
    let cU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totObj 1 := fun p q _ =>
      match p, q with
      | 1, 0 => fun (α : Fin 1 → Fin 1) =>
          have hα : α = ![(0 : Fin 1)] := by funext m; fin_cases m; exact Subsingleton.elim _ _
          hα ▸ HodgeComputer.CechDeRham.deRhamMap eU1.symm.toAlgHom 1
            (deRham1OfKaehler (KaehlerDifferential.map K K O0Ring R1 ω₀))
      | _, _ => 0
    ∃ hcU1 : (HodgeComputer.CechDeRham.cechDeRhamBicomplex (curveU1.ι ≫ sC) covCurveU1).totD 1 cU1 = 0,
      HodgeComputer.CechDeRham.H_dR_pullback (f := curveU1.ι) (sX := curveU1.ι ≫ sC) (sY := sC) rfl hU1 hC 1
        (curveC_global_oneForm_class hC ω₀ ωInf hglue) =
      HodgeComputer.CechDeRham.H_dR_equiv (curveU1.ι ≫ sC) hU1 covCurveU1 1
        ((HodgeComputer.CechDeRham.cechDeRhamComplex (curveU1.ι ≫ sC) covCurveU1).mkH 1 cU1 hcU1) := by
  sorry
