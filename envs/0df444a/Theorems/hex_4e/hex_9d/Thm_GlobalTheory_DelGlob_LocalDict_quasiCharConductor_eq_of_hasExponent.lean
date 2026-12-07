-- Prove2me | Theorems.hex_4e.hex_9d.Thm_GlobalTheory_DelGlob_LocalDict_quasiCharConductor_eq_of_hasExponent
-- name    : GlobalTheory.DelGlob.LocalDict.quasiCharConductor_eq_of_hasExponent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:50.794162+00:00
-- url     : https://prove2.me/theorems/4e9d745d-f24e-5dd0-b221-ad9adab47f8f
-- title:
--   Local Dict: quasi Char Conductor eq of has Exponent
-- statement:
--   The Local Dict construction uses the quasi Char Conductor eq of has Exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalFieldTwoVocabulariesDictionary.lean#L65-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalFieldTwoVocabulariesDictionary.lean#L65-L82

import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionary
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
open GlobalTheory GlobalTheory.DelGlob GlobalTheory.DelGlob.LocalDict
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {F}

theorem GlobalTheory.DelGlob.LocalDict.quasiCharConductor_eq_of_hasExponent (χ : Fˣ →* ℂˣ) (a : ℕ) (h : GlobalTheory.LocLanglands.HasExponent χ a) :
    GroundTheory.LocalField.quasiCharConductor χ = a := by sorry
