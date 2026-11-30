-- Prove2me | Theorems.hex_53.hex_dc.Thm_DiscreteGroups_sglob_DzType_tate_exp_one
-- name    : DiscreteGroups.sglob.DzType.tate_exp_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:25:00.638971+00:00
-- url     : https://prove2.me/theorems/53dc10c8-e44b-5ecf-8dba-546b8f83bae6
-- title:
--   Dz Type: tate exp one
-- statement:
--   The Dz Type construction uses the tate exp one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsUniformizerValuation.lean#L121-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsUniformizerValuation.lean#L121-L276

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_4c.hex_df.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsUniformizerValuation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option linter.style.haveILetI false

theorem DiscreteGroups.sglob.DzType.tate_exp_one (ψ : AddChar k Circle) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) :
    ∃ (c : kˣ) (ψb : AddChar 𝓀[k] Circle), ψb ≠ 1 ∧
      ∀ (ζ : kˣ →* ℂˣ) (ζb : 𝓀[k]ˣ →* ℂˣ), HasExponent ζ 1 →
        (∀ x : 𝒪[k]ˣ, ζ (Units.map (algebraMap 𝒪[k] k : 𝒪[k] →* k) x) =
          ζb (Units.map (IsLocalRing.residue 𝒪[k] : 𝒪[k] →* 𝓀[k]) x)) →
        ∀ e : ℂ, IsTateEps ψ ζ e →
          e = (resCard k : ℂ) ^ (-(1 : ℂ) / 2) * (((ζ c)⁻¹ : ℂˣ) : ℂ) *
            ∑ᶠ z : 𝓀[k]ˣ, (((ζb z)⁻¹ : ℂˣ) : ℂ) * (ψb (z : 𝓀[k]) : ℂ) := by sorry
