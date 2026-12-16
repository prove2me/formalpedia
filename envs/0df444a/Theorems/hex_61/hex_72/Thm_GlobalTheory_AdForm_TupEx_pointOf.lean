-- Prove2me | Theorems.hex_61.hex_72.Thm_GlobalTheory_AdForm_TupEx_pointOf
-- name    : GlobalTheory.AdForm.TupEx.pointOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:01.340748+00:00
-- url     : https://prove2.me/theorems/61722480-87f6-5255-8dec-04058b121631
-- title:
--   Tup Ex: point Of
-- statement:
--   The Tup Ex construction uses the point Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTupleChainAdelicData.lean#L236-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTupleChainAdelicData.lean#L236-L244

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_b3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartsReadingStepZero
import Definitions.hex_d5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteOrderChartsMiddleSteps
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Definitions.hex_6e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLastStepTwistBasePoint
import Definitions.hex_97.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiCComp
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_f1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveCompactLevelInvariant
import Definitions.hex_b4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFamilyCharacterExponent
import Definitions.hex_96.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditions
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotTopPtOne
import Definitions.hex_62.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotUnderTwistPrime
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_dd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicUnitaryLiftOfChartBasePointStatement
import Definitions.hex_1d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelCharacterRepsOnAdelicUnitaryPointsStatement
import Definitions.hex_e5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastStepChartBasePointCarriesStdPointStatement
import Definitions.hex_31.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsStepPointOfChartBasePointStatement
import Definitions.hex_00.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTupleChainAdelicData
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_0d.hex_5a.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_idx
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_30.hex_69.Thm_GlobalTheory_Mem_Col2_IsPtOf_extTo
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.TupEx

theorem GlobalTheory.AdForm.TupEx.pointOf {B : Base} {X : PreX B.toPre} (I : TC B X) (hI : I.Ok) (hP : TC.Pins B X) (l : I.Laws) (u : B.Word) (a : I.ι) (i : ℕ)
    (hi : i ≤ B.R.m) {C : Type} (chOf : (I.stp u a i).Cl → C) (Lb : C → Submodule (𝓞 B.host.E) (Fin (B.R.N i) → B.host.E))
    (U : C → Subgroup (TC.GA B (B.R.N i))) (chi : ∀ β, U β →* ℂˣ) (y : (I.stp u a i).Cl → TC.GA B (B.R.N i))
    (st : ∀ c, (I.stp u a i).Stab c → GL (Fin (B.R.N i)) B.host.E) (k : C → TC.GA B (B.R.N i))
    (hR : I.Reads u a i chOf Lb U chi y st k) (β : C) (hb : BaseOk I u a i (k β)) :
    ∃ (b0 : Idx I.sel (I.tup a) (I.idx a) i) (p0 : PtAt B.R I.sel (I.tup a) (I.cst a) u i),
      TC.PtOf (k β) (extTo I.SQ p0.1.1) ∧ p0.1.1.deco.1.N = Formalism.L2.Col.stdLat B.fields.E (B.R.N i) ∧
      ∀ c, chOf c = β → c.1 = b0 ∧ cosetIn ((I.stp u a i).rep c) = cosetIn p0 := by sorry
