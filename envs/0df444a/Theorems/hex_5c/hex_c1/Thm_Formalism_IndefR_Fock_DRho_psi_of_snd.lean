-- Prove2me | Theorems.hex_5c.hex_c1.Thm_Formalism_IndefR_Fock_DRho_psi_of_snd
-- name    : Formalism.IndefR.Fock.DRho.psi_of_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:27.782586+00:00
-- url     : https://prove2.me/theorems/5cc125b6-36b5-51f1-abad-9a681090dc46
-- title:
--   DRho: psi of snd
-- statement:
--   The DRho construction uses the psi of snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L173-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L173-L178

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
variable (D)

theorem Formalism.IndefR.Fock.DRho.psi_of_snd {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (y : AF D.host.F)
    (hy : sndA D.host.F y = 0) :
    ψ y = Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) *
      ∑ ρ, Eqv.thetaC D ρ (fstA D.host.F y ⊗ₜ[D.host.F] (1 : D.host.E))) := by sorry
