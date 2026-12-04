-- Prove2me | Theorems.hex_88.hex_e4.Thm_Formalism_IndefR_Fock_DRho_dRho_eq
-- name    : Formalism.IndefR.Fock.DRho.dRho_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:08:27.066482+00:00
-- url     : https://prove2.me/theorems/88e481ee-7a92-5992-af63-9e3b2e353df3
-- title:
--   DRho: d Rho eq
-- statement:
--   The DRho construction uses the d Rho eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L626-L632
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L626-L632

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

theorem Formalism.IndefR.Fock.DRho.dRho_eq (hψ : IsStdChar D ψ (-1)) (hLine : LineAtExists D) (τ : D.what₂.Tau)
    (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) {f : WO S T → ℂ} (x : WO S T) (hd : DifferentiableAt ℝ (G f x) 0) :
    dRho (heisO ψ S T) (Eqv.thetaC D) τ z f x =
      -(Real.pi : ℂ) * Complex.I * (phR S T x (sg τ z) : ℂ) * f x + fderiv ℝ (G f x) 0 (sg τ z) := by sorry
