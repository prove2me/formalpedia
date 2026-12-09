-- Prove2me | Theorems.hex_89.hex_f3.Thm_GlobalTheory_ConjExt_exists_thP
-- name    : GlobalTheory.ConjExt.exists_thP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:38:00.895778+00:00
-- url     : https://prove2.me/theorems/89f3a315-435e-5f16-9b4c-a88f43088f09
-- title:
--   Conj Ext: exists th P
-- statement:
--   The Conj Ext construction uses the exists th P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelsWith.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelsWith.lean#L76-L85

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_58.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastStepIntertwinerOneTupleAllTuplesStatement
import Definitions.hex_5d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoPOfIsIoWAt
import Definitions.hex_cb.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PItYOfOne
import Definitions.hex_0e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpOfOrder
import Definitions.hex_83.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsLevelCharacterConditionsHoldStatement
import Definitions.hex_58.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaLiftMultiplicitySpacesOfPublishedStatement
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_c4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLastStepRealIntertwinerStatement
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerStepsOfStepsOK
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultiplicityLiftLastChainStepStatement
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_d4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectorsStatement
import Definitions.hex_f4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaLiftLinearMapCuspFormMultiplicityStatement
import Definitions.hex_6f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnSumMemRange
import Definitions.hex_7d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelsWith
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConjExt
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
set_option maxHeartbeats 4000000

theorem GlobalTheory.ConjExt.exists_thP (h₃ : GlobalTheory.Published.CuspRapidDecay) (hL : R.toLevCh.Is A.μ0) (hF : R.IsFam) (hM : R.IsModels) (hω : R.thP_ωP)
    (hv : R.thP_vP) (t₀ : T)
    (hI : ∀ i, IsIoW R.θ (R.MW i (sg0 D A)) (R.cV i) (R.ωP i t₀) (R.ptP i t₀) (RealDat.Delta i) (R.ioP i)) :
    ∃ thF thG, ({ R with thF := thF, thG := thG } : RealDat D A Ks).IsThP := by sorry
