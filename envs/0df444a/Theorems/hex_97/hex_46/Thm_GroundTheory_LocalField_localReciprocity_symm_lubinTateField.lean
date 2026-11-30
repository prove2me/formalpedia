-- Prove2me | Theorems.hex_97.hex_46.Thm_GroundTheory_LocalField_localReciprocity_symm_lubinTateField
-- name    : GroundTheory.LocalField.localReciprocity_symm_lubinTateField
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:13:22.011131+00:00
-- url     : https://prove2.me/theorems/97469c02-5e6e-5c68-b8e1-08cb3728efd0
-- title:
--   Local Field: local Reciprocity symm lubin Tate Field
-- statement:
--   The Local Field construction uses the local Reciprocity symm lubin Tate Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L24-L45

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
include hf

theorem GroundTheory.LocalField.localReciprocity_symm_lubinTateField {n : ℕ} (hn : 0 < n) (u : 𝒪[K]ˣ) (k : ℤ)
    {τ : Ω ≃ₐ[K] Ω} (hτd : unramifiedDegree K Ω τ = Multiplicative.ofAdd (k : ℤ̂))
    (hτ : ∀ x ∈ lubinTateTorsion Ω (hπ := hπ) hf n,
      lubinTateGalPointMap (hπ := hπ) hf τ x = ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) • x) :
    haveI : IsSepClosed Ω := IsSepClosure.sep_closed K
    (localReciprocity (lubinTateField Ω hπ hf n)).symm
        (unitUniformizerPow hπ u k : Kˣ ⧸ (normUnits K (lubinTateField Ω hπ hf n)).range) =
      Abelianization.of (τ.restrictNormal (lubinTateField Ω hπ hf n)) := by sorry
