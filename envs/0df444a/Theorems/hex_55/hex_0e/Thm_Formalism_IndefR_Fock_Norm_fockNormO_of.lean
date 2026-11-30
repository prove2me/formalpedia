-- Prove2me | Theorems.hex_55.hex_0e.Thm_Formalism_IndefR_Fock_Norm_fockNormO_of
-- name    : Formalism.IndefR.Fock.Norm.fockNormO_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:39:28.692505+00:00
-- url     : https://prove2.me/theorems/550ea628-e996-527e-acd4-1063460805fe
-- title:
--   Norm: fock Norm O of
-- statement:
--   The Norm construction uses the fock Norm O of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjInvOfReal.lean#L20-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjInvOfReal.lean#L20-L73

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_18.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjInvOfReal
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
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Norm
open Formalism.IndefR.Fock.Sk Formalism.IndefR.Fock.CCR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Classical

theorem Formalism.IndefR.Fock.Norm.fockNormO_of (hccr : CCRTheta D) (hnorm : FockNormAbs) (hskew : DRhoSkew D) (hint : ThetaIntO D)
    (hT : ThetaDRho D) : FockNormO D := by sorry
