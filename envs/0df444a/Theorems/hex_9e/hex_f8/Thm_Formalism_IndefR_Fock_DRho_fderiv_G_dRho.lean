-- Prove2me | Theorems.hex_9e.hex_f8.Thm_Formalism_IndefR_Fock_DRho_fderiv_G_dRho
-- name    : Formalism.IndefR.Fock.DRho.fderiv_G_dRho
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:03.048205+00:00
-- url     : https://prove2.me/theorems/9ef8b8a4-5a28-5de2-8eb5-6ae9ee58b620
-- title:
--   DRho: fderiv G d Rho
-- statement:
--   The DRho construction uses the fderiv G d Rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L854-L885
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L854-L885

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Fock.DRho.fderiv_G_dRho (hψ : IsStdChar D ψ (-1)) (hLine : LineAtExists D) (τ' : D.what₂.Tau)
    (w : Matrix (Fin T.rank) (Fin S.rank) ℂ) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (x : WO S T)
    (v : V D T.rank S.rank) :
    fderiv ℝ (G (dRho (heisO ψ S T) (Eqv.thetaC D) τ' w f) x) 0 v =
      -(Real.pi : ℂ) * Complex.I * (lCL S T (sg τ' w) v : ℂ) * f x +
        -(Real.pi : ℂ) * Complex.I * (phR S T x (sg τ' w) : ℂ) * fderiv ℝ (G f x) 0 v +
        fderiv ℝ (fderiv ℝ (G f x)) 0 v (sg τ' w) := by sorry
