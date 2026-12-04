-- Prove2me | Theorems.hex_95.hex_e5.Thm_Formalism_IndefR_Fock_Der_annihPolOne
-- name    : Formalism.IndefR.Fock.Der.annihPolOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:45.133218+00:00
-- url     : https://prove2.me/theorems/95e53f45-3143-56a7-b837-8058b9440b8b
-- title:
--   Der: annih Pol One
-- statement:
--   The Der construction uses the annih Pol One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L241-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L241-L252

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.Der.annihPolOne (hF : FCoordFacts) {pS pT : ℕ} {GS sS BS : Matrix (Fin n) (Fin n) ℂ}
    {GT sT BT : Matrix (Fin m) (Fin m) ℂ} (hS : IsONBasis GS sS BS pS) (hT : IsONBasis GT sT BT pT)
    (τ : D.what₂.Tau) (z : Matrix (Fin m) (Fin n) ℂ) :
    dzPol τ BS BT pS pT z (1 : MvPolynomial (FVar D m n) ℂ) +
      MvPolynomial.C Complex.I * dzPol τ BS BT pS pT (cplxO sS sT z) 1 = 0 := by sorry
