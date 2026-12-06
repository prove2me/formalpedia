-- Prove2me | Theorems.hex_d6.hex_66.Thm_GlobalTheory_LowTopCore_isLift_of_ofCore
-- name    : GlobalTheory.LowTopCore.isLift_of_ofCore
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:47:43.49021+00:00
-- url     : https://prove2.me/theorems/d6662a2b-d759-56b2-ae15-5be585734bb8
-- title:
--   Low Top Core: is Lift of of Core
-- statement:
--   The Low Top Core construction uses the is Lift of of Core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftAdjointEigenvalueLowerBoundBaseEmbedding.lean#L120-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftAdjointEigenvalueLowerBoundBaseEmbedding.lean#L120-L130

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_7f.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
import Definitions.hex_a8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookPlusLeMainTerm
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_91.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LevelVectorSizeBounds
import Definitions.hex_ca.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelEigenpartsAndConjugateCharactersStatement
import Definitions.hex_a4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAdjointEigenvalueLowerBoundBaseEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.IndefR.Mult
open GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.FormTies GlobalTheory.BigOn
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.Survey.LevelVectorSizeBounds
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LowTopCore
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)

theorem GlobalTheory.LowTopCore.isLift_of_ofCore {F : Face D A} (h : GlobalTheory.Hk3.Core R F) (i : Fin D.R.m) (t : T0)
    (th : (R.HV i t).H →ₗ[ℂ] (R.HW i (sg0 D A)).H) (hth : ∀ x, (R.HW i (sg0 D A)).e (th x) = R.thF i t x) :
    IsLift R i (sg0 D A) (R.ωP i t) (R.ptP i t) (R.cV i) (R.ioP i) (R.νV i t) (R.fdV i t) (R.HV i t) th := by sorry
