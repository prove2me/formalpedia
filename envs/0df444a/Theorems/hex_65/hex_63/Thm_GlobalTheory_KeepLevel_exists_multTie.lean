-- Prove2me | Theorems.hex_65.hex_63.Thm_GlobalTheory_KeepLevel_exists_multTie
-- name    : GlobalTheory.KeepLevel.exists_multTie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:50:10.346223+00:00
-- url     : https://prove2.me/theorems/656302fe-8cc8-5b1b-b924-9cdaa7461555
-- title:
--   Keep Level: exists mult Tie
-- statement:
--   The Keep Level construction uses the exists mult Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodProjectorLevelMultiplicitySpaceMemGoodRows.lean#L134-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodProjectorLevelMultiplicitySpaceMemGoodRows.lean#L134-L140

import Mathlib
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Definitions.hex_79.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActEqTranslate
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChainStatement
import Definitions.hex_50.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorLevelMultiplicitySpaceMemGoodRows
import Theorems.hex_5c.hex_fe.Thm_GlobalTheory_Mem_Th_exists_multTie
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KeepLevel
open GlobalTheory.Mem GlobalTheory.Mem.Th GlobalTheory.ChainEquiv
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}

theorem GlobalTheory.KeepLevel.exists_multTie {F : Face D A} {tup : T → D.what₂.Tup} {b : Bool} {EE : Type} [NormedAddCommGroup EE]
    [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] {S : RowSide D EE} (hF : GlobalTheory.Published.HarishChandraFinite)
    (hD : GlobalTheory.Published.CuspRapidDecay) (hl : R.toLevCh.Is A.μ0) (hg : R.IsGrp F) (hM : R.IsModels) (hc : R.IsChain)
    (hinj : Function.Injective tup) (Y : SideTie R F tup b S) :
    ∃ (c : ∀ μ, HChain D.R.m EE (S.Amb μ)) (Y' : SideTie R F tup b (withChain S c)),
      Y'.eE = Y.eE ∧ Y'.eA = Y.eA ∧ (∀ μ, (withChain S c).iota μ = S.iota μ) ∧ Nonempty (MultTie Y') := by sorry
