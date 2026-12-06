-- Prove2me | Theorems.hex_7b.hex_9c.Thm_PositivityTheory_Rg_BcB_F_Rig_hasSatGL_of_isSubquotient
-- name    : PositivityTheory.Rg.BcB.F.Rig.hasSatGL_of_isSubquotient
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:38:51.16213+00:00
-- url     : https://prove2.me/theorems/7b9c8d32-540a-557b-910f-df639d947bd4
-- title:
--   Rig: has Sat GL of is Subquotient
-- statement:
--   The Rig construction uses the has Sat GL of is Subquotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SatakeRigidity/LRSplit.lean#L113-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SatakeRigidity/LRSplit.lean#L113-L140

import Mathlib
import Definitions.hex_72.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_SplitSatPre
import Definitions.hex_0d.hex_11.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_SphLocProd
import Definitions.hex_51.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_UnramB
import Definitions.hex_7f.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_SplitSph
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedOfSphericalVectorDictionary
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_23.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfIsCompAlongSplit
import Definitions.hex_65.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRSplit
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
omit [IsCMField E]

theorem PositivityTheory.Rg.BcB.F.Rig.hasSatGL_of_isSubquotient {w : HeightOneSpectrum (𝓞 E)} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (hρs : IsSmooth ρ)
    (σ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) W) (hsub : GlobalTheory.SmGL.IsSubquotient σ ρ)
    (hsph : GlobalTheory.LGrp.IsSpherical σ (GlobalTheory.LFun.KGL w n)) (B : Multiset ℂˣ)
    (hsat : ∀ f ∈ fixed ρ (GlobalTheory.LFun.KGL w n), f ≠ 0 → GlobalTheory.LFun.IsSatVecGL w ρ f B) :
    GlobalTheory.LFun.HasSatGL w σ B := by sorry
