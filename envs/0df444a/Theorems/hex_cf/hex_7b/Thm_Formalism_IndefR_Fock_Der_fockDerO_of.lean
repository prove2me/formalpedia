-- Prove2me | Theorems.hex_cf.hex_7b.Thm_Formalism_IndefR_Fock_Der_fockDerO_of
-- name    : Formalism.IndefR.Fock.Der.fockDerO_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:43:17.829485+00:00
-- url     : https://prove2.me/theorems/cf7b2bb2-b169-5dc9-9e60-ae5c6a965991
-- title:
--   Der: fock Der O of
-- statement:
--   The Der construction uses the fock Der O of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L370-L638
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L370-L638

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
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
set_option maxHeartbeats 1000000
open Classical

theorem Formalism.IndefR.Fock.Der.fockDerO_of (hT : ThetaDRho D) (hL : DRhoLin D) (hC : DRhoComm D) (hA : QuadCommPol D) (hF : FCoordFacts)
    (hB : DRhoPoly D) (hH : HeisFarDRho D) (hS : OmSmoothO D) (hDR : OmDerDRho D) (hFar : OmDerFar D)
    (hSk : OmDerSkew D) (hV : VacSchur D) : FockDerO D := by sorry
