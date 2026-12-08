-- Prove2me | Theorems.hex_83.hex_a3.Thm_GlobalTheory_LowRow_CuspLift_liftIsCuspC
-- name    : GlobalTheory.LowRow.CuspLift.liftIsCuspC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:14:44.57317+00:00
-- url     : https://prove2.me/theorems/83a30615-d537-5ec6-9ce4-1e6360964c6b
-- title:
--   Cusp Lift: lift Is Cusp C
-- statement:
--   The Cusp Lift construction uses the lift Is Cusp C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLiftMemCuspFormMultiplicitySpace.lean#L22-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLiftMemCuspFormMultiplicitySpace.lean#L22-L49

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_fe.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaLiftLinearMapCuspFormMultiplicity
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Definitions.hex_aa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalLevelFixesFockVectorsFiniteDatum
import Definitions.hex_66.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftModelHolomorphicOverReflexFieldStatement
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LoweringPartKillsFockProductMinorsStatement
import Definitions.hex_37.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFockVectorHeisenbergAverageIsotropicEqZeroStatement
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLiftMemCuspFormMultiplicitySpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
open GlobalTheory GlobalTheory.LowRow GlobalTheory.LowRow.CuspLift

theorem GlobalTheory.LowRow.CuspLift.liftIsCuspC : GlobalTheory.Published.CuspRapidDecay → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
    {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
    (F : Face D A), LiftIsCuspC R F := by sorry
