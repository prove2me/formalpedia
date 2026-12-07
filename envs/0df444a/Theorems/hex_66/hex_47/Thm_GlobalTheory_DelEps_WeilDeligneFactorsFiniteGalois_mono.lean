-- Prove2me | Theorems.hex_66.hex_47.Thm_GlobalTheory_DelEps_WeilDeligneFactorsFiniteGalois_mono
-- name    : GlobalTheory.DelEps.WeilDeligneFactorsFiniteGalois.mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:51:11.616266+00:00
-- url     : https://prove2.me/theorems/6647f71f-277a-5611-8824-b6f22d238e98
-- title:
--   Weil Deligne Factors Finite Galois: mono
-- statement:
--   The Weil Deligne Factors Finite Galois construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsLocGaloisFactorsThrough.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsLocGaloisFactorsThrough.lean#L56-L57

import Mathlib
import Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
import Definitions.hex_e5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLocGaloisFactorsThrough
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.WeilRestrict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelEps
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}

theorem GlobalTheory.DelEps.WeilDeligneFactorsFiniteGalois.mono {m n : ℕ} (hmn : m ≤ n) (H : WeilDeligneFactorsFiniteGalois n) : WeilDeligneFactorsFiniteGalois m := by sorry
