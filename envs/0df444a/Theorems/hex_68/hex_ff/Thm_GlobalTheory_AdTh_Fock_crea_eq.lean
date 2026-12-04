-- Prove2me | Theorems.hex_68.hex_ff.Thm_GlobalTheory_AdTh_Fock_crea_eq
-- name    : GlobalTheory.AdTh.Fock.crea_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:52:50.110679+00:00
-- url     : https://prove2.me/theorems/68ff2c61-85e2-598b-9771-41c5c6ae0333
-- title:
--   Fock: crea eq
-- statement:
--   The Fock construction uses the crea eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPureTensorAtOriginEqThetaSeries.lean#L156-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockPureTensorAtOriginEqThetaSeries.lean#L156-L179

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_db.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnnihilationCreationPeriodCoordinates
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorOriginEqPolyDeriv
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_3d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermCColMulVec
import Definitions.hex_72.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxOfIsONFr
import Definitions.hex_62.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiHalfSymplecticOrthonormalFrameStatement
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_9f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThAHeisEntireLinearInjective
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPureTensorAtOriginEqThetaSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.Fock
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.Ker (gaussR)
variable {D : D7} {θ : InfFam D} {r g : ℕ}
variable {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} {hr : W.rank = r} {X : Data D.host.E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {x : Frame X.Ψ r}

theorem GlobalTheory.AdTh.Fock.crea_eq (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hV : V.gram = 1) (hn : Even V.rank)
    (hM : IsMod W hr X) (hS : IsSympl X bas) (hx0 : IsONFr X x) (hd : x ∈ X.dom)
    {s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ} (hs : IsInvOf W hr X x s) (G : WO V W → ℂ)
    (Φ : (Fin V.rank → Fin g → ℂ) → ℂ) (hΦ : Differentiable ℝ Φ)
    (hG : ∀ w : WO V W, w.map (finPart D) = 0 →
      G w = gaussR X bas idx x (zOf θ V W hr X idx x w) * Φ (zOf θ V W hr X idx x w))
    (τ : D.what₂.Tau) (z : Matrix (Fin W.rank) (Fin V.rank) ℂ) (u : Fin V.rank → Fin g → ℂ)
    (hu : zOf θ V W hr X idx x (lineAt θ τ z 1) = u) (w : WO V W) (hw : w.map (finPart D) = 0) :
    crea (heisO ψ V W) θ τ (cplxO 1 (s τ)) z G w =
      gaussR X bas idx x (zOf θ V W hr X idx x w) *
        (2 * ((-(Real.pi * ∑ k, hx X bas idx x (u k) (zOf θ V W hr X idx x w k))) * Φ (zOf θ V W hr X idx x w) +
          (1 / 2 : ℂ) * (fderiv ℝ Φ (zOf θ V W hr X idx x w) u -
            I * fderiv ℝ Φ (zOf θ V W hr X idx x w) (I • u)))) := by sorry
