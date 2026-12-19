-- Prove2me | Theorems.hex_65.hex_34.Thm_GlobalTheory_LocGL_LenOneSupport_hasSupport_first_of_isL_len_one
-- name    : GlobalTheory.LocGL.LenOneSupport.hasSupport_first_of_isL_len_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:11:18.28488+00:00
-- url     : https://prove2.me/theorems/65349a5f-f623-5767-8076-7f3a83d13d52
-- title:
--   Len One Support: has Support first of is L len one
-- statement:
--   The Len One Support construction uses the has Support first of is L len one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SupercuspidalSupportOfLengthOneLanglandsDatum.lean#L44-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SupercuspidalSupportOfLengthOneLanglandsDatum.lean#L44-L66

import Mathlib
import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_21.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NoMonodromyOfMemWeilDeligneListSum
import Definitions.hex_c0.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedNeBotOfIsSubquotient
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaAndZelevinskyPolynomialRing
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BernsteinZelevinskyFinitenessHolds
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupercuspidalSupportOfLengthOneLanglandsDatum
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.LenOneSupport
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocGL.LenOneSupport.hasSupport_first_of_isL_len_one : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (c : ℕ) (Δ : Fin c → Segment k) (x : IrrGL k), (∀ i, (Δ i).len = 1) →
    IsL ((List.ofFn Δ : List (Segment k)) : Multiset (Segment k)) x.rep →
    HasSupport x.rep (Finset.univ.val.map fun i => (Δ i).first) := by sorry
