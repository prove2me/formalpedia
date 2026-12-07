-- Prove2me | Theorems.hex_71.hex_9d.Thm_P2M_GlobalTheory_SquareAgree_HeisCov_hTens_eq_trace__08fdf5a561cb
-- name    : P2M_GlobalTheory_SquareAgree_HeisCov_hTens_eq_trace__08fdf5a561cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:36.149745+00:00
-- url     : https://prove2.me/theorems/719d7360-909e-5851-8318-c359674aa956
-- title:
--   P2 M Global Theory Square Agree Heis Cov h Tens eq trace  08fdf5a561cb: P2 M Global Theory Square Agree Heis Cov h Tens eq trace  08fdf5a561cb
-- statement:
--   The P2 M Global Theory Square Agree Heis Cov h Tens eq trace  08fdf5a561cb construction uses the P2 M Global Theory Square Agree Heis Cov h Tens eq trace  08fdf5a561cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchrodingerThetaDatumHeisenbergOriented.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchrodingerThetaDatumHeisenbergOriented.lean#L74-L80

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_6b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenPtSubset
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_ea.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerThetaDatumHeisenbergOriented
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.SquareAgree GlobalTheory.SquareAgree.HeisCov
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_GlobalTheory_SquareAgree_HeisCov_hTens_eq_trace__08fdf5a561cb {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) (c' : A →+* A)
    (hc : ∀ a, c a = c' a) {α β : Type} [Fintype α] [Fintype β] (JA : Matrix α α A) (JB : Matrix β β A)
    (x y : Matrix α β A) : GlobalTheory.WeilM.hTens c JA JB x y = (xᵀ * JA * y.map c' * JBᵀ).trace := by sorry

alias «GlobalTheory».«SquareAgree».«HeisCov».«hTens_eq_trace'» := P2M_GlobalTheory_SquareAgree_HeisCov_hTens_eq_trace__08fdf5a561cb
