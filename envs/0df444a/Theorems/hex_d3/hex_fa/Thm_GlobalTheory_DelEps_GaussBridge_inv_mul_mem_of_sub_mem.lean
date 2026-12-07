-- Prove2me | Theorems.hex_d3.hex_fa.Thm_GlobalTheory_DelEps_GaussBridge_inv_mul_mem_of_sub_mem
-- name    : GlobalTheory.DelEps.GaussBridge.inv_mul_mem_of_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:01:23.558975+00:00
-- url     : https://prove2.me/theorems/d3fa209d-342c-5e38-acdd-af50834153a1
-- title:
--   Gauss Bridge: inv mul mem of sub mem
-- statement:
--   The Gauss Bridge construction uses the inv mul mem of sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonFactorsAtOneHalf.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EpsilonFactorsAtOneHalf.lean#L44-L52

import Mathlib
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_19.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTateEpsTateEpsAndNeZero
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionary
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_21.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonFactorsAtOneHalf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DelEps GlobalTheory.DelEps.GaussBridge
open GroundTheory.LocalField (valBall unitFiltrationUnits addCharConductor quasiCharConductor
  IsUnramifiedChar unifUnit unitsModRep unitsModFiltration unitsModCoset gaussSum)
local notation "ordF" => GroundTheory.LocalField.ord
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.DelEps.GaussBridge.inv_mul_mem_of_sub_mem {a : ℕ} (ha : 1 ≤ a) {y z : Fˣ} {m : ℤ} (hy : ordF (y : F) = m)
    (h : (z : F) - y ∈ valBall F (m + a)) : y⁻¹ * z ∈ unitFiltrationUnits F a := by sorry
