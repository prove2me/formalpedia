-- Prove2me | Theorems.hex_ab.hex_a6.Thm_P2M_RH_GlobalTheory_LocRatPt_locPt_val_fb907789e21e8cd3
-- name    : P2M_RH_GlobalTheory_LocRatPt_locPt_val_fb907789e21e8cd3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:19:04.701568+00:00
-- url     : https://prove2.me/theorems/aba682a6-4914-5ba4-971c-c3dbf5cabd76
-- title:
--   P2 M RH Global Theory Loc Rat Pt loc Pt val fb907789e21e8cd3: P2 M RH Global Theory Loc Rat Pt loc Pt val fb907789e21e8cd3
-- statement:
--   The P2 M RH Global Theory Loc Rat Pt loc Pt val fb907789e21e8cd3 construction uses the P2 M RH Global Theory Loc Rat Pt loc Pt val fb907789e21e8cd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/LocalPointsIntegralAlmostAll.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/LocalPointsIntegralAlmostAll.lean#L36-L38

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_00.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_01.hex_34.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CocycleMultiplicative
import Definitions.hex_9e.hex_83.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalPointsIntegralAlmostAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocRatPt
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_RH_GlobalTheory_LocRatPt_locPt_val_fb907789e21e8cd3 (hU : Unr E) (w : Pl E) (γ : UE E n) :
    (locPt w γ).1 = GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) γ.1 := by sorry

alias «GlobalTheory».«LocRatPt».«locPt_val» := P2M_RH_GlobalTheory_LocRatPt_locPt_val_fb907789e21e8cd3
