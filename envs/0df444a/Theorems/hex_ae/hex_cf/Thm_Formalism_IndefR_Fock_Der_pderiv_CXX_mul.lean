-- Prove2me | Theorems.hex_ae.hex_cf.Thm_Formalism_IndefR_Fock_Der_pderiv_CXX_mul
-- name    : Formalism.IndefR.Fock.Der.pderiv_CXX_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:44:43.190835+00:00
-- url     : https://prove2.me/theorems/aecf6942-47ff-5205-85be-5412b9085301
-- title:
--   Der: pderiv CXX mul
-- statement:
--   The Der construction uses the pderiv CXX mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L853-L857
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L853-L857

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
variable {σ K : Type} [DecidableEq σ] [Fintype K] [DecidableEq K]

theorem Formalism.IndefR.Fock.Der.pderiv_CXX_mul (a : ℂ) (b b' c : σ) (R : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv c (MvPolynomial.C a * MvPolynomial.X b * MvPolynomial.X b' * R) =
      MvPolynomial.C a * (MvPolynomial.X b * (MvPolynomial.X b' * MvPolynomial.pderiv c R + if b' = c then R else 0) +
        if b = c then MvPolynomial.X b' * R else 0) := by sorry
