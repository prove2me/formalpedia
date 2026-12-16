-- Prove2me | Theorems.hex_89.hex_d6.Thm_GalTw_GlobalTheory_RoadU_Window_len_eq_one
-- name    : GalTw.GlobalTheory.RoadU.Window.len_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:42:16.49538+00:00
-- url     : https://prove2.me/theorems/89d6f8fc-0ba8-5a0a-ab0b-db42b05597d3
-- title:
--   Window: len eq one
-- statement:
--   The Window construction uses the len eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalGaloisCompatibility/ToralDeRham/NormEqOneOfIsUnitarisable.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalGaloisCompatibility/ToralDeRham/NormEqOneOfIsUnitarisable.lean#L28-L36

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_7a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupercuspidalSupportTwistNuCharactersStatement
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Holds7SizeAway
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_9c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodToralOfIsSubquotientProdIrr
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfHasSupportSingleton
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_4c.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_Chl
import Definitions.hex_d9.hex_06.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_ToralDeRham_NormEqOneOfIsUnitarisable
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_7d.hex_e6.Thm_GlobalTheory_CompanionTheory_FineL_len_eq_one
import Theorems.hex_68.hex_45.Thm_GlobalTheory_FourClauses_len
import Theorems.hex_e4.hex_59.Thm_GlobalTheory_LocGL_IrrGL_IsEssSqInt_nu
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RoadU
open GalTw
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GalTw.GlobalTheory GalTw.GlobalTheory.RoadU GalTw.GlobalTheory.RoadU.Window
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GalTw.GlobalTheory.RoadU.Window.len_eq_one {Δ : Segment k} {s : ℂ} {S : Multiset (IrrGL k)} (hS : Unlinked S)
    (hm : ∀ a, (Δ.term a).nu s ∈ S) : Δ.len = 1 := by sorry
