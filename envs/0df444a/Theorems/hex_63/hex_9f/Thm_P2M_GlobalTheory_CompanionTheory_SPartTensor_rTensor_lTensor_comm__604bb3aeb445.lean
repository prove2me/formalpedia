-- Prove2me | Theorems.hex_63.hex_9f.Thm_P2M_GlobalTheory_CompanionTheory_SPartTensor_rTensor_lTensor_comm__604bb3aeb445
-- name    : P2M_GlobalTheory_CompanionTheory_SPartTensor_rTensor_lTensor_comm__604bb3aeb445
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:29:37.948482+00:00
-- url     : https://prove2.me/theorems/639f7c96-0baa-55ab-b018-c5a3b6693415
-- title:
--   P2 M Global Theory Companion Theory SPart Tensor r Tensor l Tensor comm  604bb3aeb445: P2 M Global Theory Companion Theory SPart Tensor r Tensor l Tensor comm  604bb3aeb445
-- statement:
--   The P2 M Global Theory Companion Theory SPart Tensor r Tensor l Tensor comm  604bb3aeb445 construction uses the P2 M Global Theory Companion Theory SPart Tensor r Tensor l Tensor comm  604bb3aeb445 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvFinSSOneNot.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvFinSSOneNot.lean#L29-L34

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SPartTensor
variable {F E A R : Type} [Field F] [Field E] [Algebra F E] [CommRing A] [Algebra F A] [CommRing R] [Algebra F R]

theorem P2M_GlobalTheory_CompanionTheory_SPartTensor_rTensor_lTensor_comm__604bb3aeb445 (p : A →ₐ[F] R) (σ : E →ₐ[F] E) (x : A ⊗[F] E) :
    tP p (sigR A σ x) = sigR R σ (tP p x) := by sorry

alias «GlobalTheory».«CompanionTheory».«SPartTensor».«rTensor_lTensor_comm₂» := P2M_GlobalTheory_CompanionTheory_SPartTensor_rTensor_lTensor_comm__604bb3aeb445
