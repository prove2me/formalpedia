-- Prove2me | Theorems.hex_7a.hex_4f.Thm_DiscreteGroups_T1_Desc_norm_eq_one_of_module
-- name    : DiscreteGroups.T1.Desc.norm_eq_one_of_module
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:20:10.235494+00:00
-- url     : https://prove2.me/theorems/7a4f795f-bee4-5a16-8322-206683b9df14
-- title:
--   Desc: norm eq one of module
-- statement:
--   The Desc construction uses the norm eq one of module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/UnitOf.lean#L56-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/UnitOf.lean#L56-L127

import Mathlib
import Definitions.hex_98.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_DescentOfLocalGlobalInputs
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_56.hex_20.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_UnitOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.Desc
variable {E : Type} [Field E] [NumberField E]

theorem DiscreteGroups.T1.Desc.norm_eq_one_of_module [IsTotallyComplex E] (χ : (AdeleRing (𝓞 E) E)ˣ →* ℂˣ) (hc : Continuous χ)
    (hd : ∀ k : Eˣ, χ (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom k) = 1)
    (x₀ : (AdeleRing (𝓞 E) E)ˣ) (h0 : ‖((χ x₀ : ℂˣ) : ℂ)‖ = 1)
    (h1 : (GroundTheory.Global.IdeleGroup.ideleModule E x₀ : ℝ) ≠ 1) (x : (AdeleRing (𝓞 E) E)ˣ) :
    ‖((χ x : ℂˣ) : ℂ)‖ = 1 := by sorry
