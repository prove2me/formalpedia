-- Prove2me | Theorems.hex_69.hex_40.Thm_P2M_Formalism_IndefR_Fock_Der_pderiv_CX_mul__3bd3fa5da5cb
-- name    : P2M_Formalism_IndefR_Fock_Der_pderiv_CX_mul__3bd3fa5da5cb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:54.193851+00:00
-- url     : https://prove2.me/theorems/69404db8-c687-56b7-ad0c-e50b21fe8686
-- title:
--   P2 M Formalism Indef R Fock Der pderiv CX mul  3bd3fa5da5cb: P2 M Formalism Indef R Fock Der pderiv CX mul  3bd3fa5da5cb
-- statement:
--   The P2 M Formalism Indef R Fock Der pderiv CX mul  3bd3fa5da5cb construction uses the P2 M Formalism Indef R Fock Der pderiv CX mul  3bd3fa5da5cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L843-L846
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L843-L846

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

theorem P2M_Formalism_IndefR_Fock_Der_pderiv_CX_mul__3bd3fa5da5cb (a : ℂ) (b c : σ) (R : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv c (MvPolynomial.C a * MvPolynomial.X b * R) =
      MvPolynomial.C a * (MvPolynomial.X b * MvPolynomial.pderiv c R + if b = c then R else 0) := by sorry

alias «Formalism».«IndefR».«Fock».«Der».«pderiv_CX_mul'» := P2M_Formalism_IndefR_Fock_Der_pderiv_CX_mul__3bd3fa5da5cb
