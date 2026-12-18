-- Prove2me | Theorems.hex_c7.hex_1d.Thm_GlobalTheory_LowFilt_IsOpp_exists_ker_vec
-- name    : GlobalTheory.LowFilt.IsOpp.exists_ker_vec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:46:21.059097+00:00
-- url     : https://prove2.me/theorems/c71dcd8e-860a-581c-bef1-2520c844546c
-- title:
--   Is Opp: exists ker vec
-- statement:
--   The Is Opp construction uses the exists ker vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVectorMapsIntoIdealOfNotOntoMod.lean#L76-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVectorMapsIntoIdealOfNotOntoMod.lean#L76-L92

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_aa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveModOfSurjectiveModOpposite
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorMapsIntoIdealOfNotOntoMod
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.LowFilt
open scoped TensorProduct

theorem GlobalTheory.LowFilt.IsOpp.exists_ker_vec : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
    {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (y : D.La →ₗ[𝓞 E] X) (Z Z' : Submodule (𝓞 E) D.La) (h : IsOpp D Z Z')
    (hr : Module.finrank (𝓞 E) Z = Module.finrank (𝓞 E) X) (𝔭 : Ideal (𝓞 E)) (h𝔭 : 𝔭.IsMaximal)
    (hi : img D y Z' 𝔭 ≠ ⊤),
    ∃ v : Z', y v ∈ 𝔭 • (⊤ : Submodule (𝓞 E) X) ∧ ∃ ℓ₀ : Z' →ₗ[𝓞 E] 𝓞 E, ℓ₀ v ∉ 𝔭 := by sorry
