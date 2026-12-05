-- Prove2me | Theorems.hex_5c.hex_1b.Thm_GlobalTheory_ArchRec_PairTensor_ctr_add
-- name    : GlobalTheory.ArchRec.PairTensor.ctr_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:11:02.723267+00:00
-- url     : https://prove2.me/theorems/5c1b165e-0c58-5109-8238-bf4db60362a7
-- title:
--   Pair Tensor: ctr add
-- statement:
--   The Pair Tensor construction uses the ctr add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairingTensor.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairingTensor.lean#L46-L51

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Definitions.hex_8c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairingTensor
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_b3.hex_4c.Thm_GlobalTheory_InvPairingTensor_exists_frame
import Theorems.hex_06.hex_2a.Thm_GlobalTheory_InvPairingTensor_exists_real_parts
import Theorems.hex_05.hex_48.Thm_GlobalTheory_InvPairingTensor_inner_act_skew
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.PairTensor
open GlobalTheory.InvPairingTensor (exists_real_parts inner_act_skew exists_frame)
variable {p q : ℕ} {T : GrpData p q} (R : DSRep T)

theorem GlobalTheory.ArchRec.PairTensor.ctr_add (U : Type) [AddCommGroup U] [Module ℂ U] (v w : R.HK.V) (z : R.HK.V ⊗[ℂ] U) :
    ctr R U (v + w) z = ctr R U v z + ctr R U w z := by sorry
