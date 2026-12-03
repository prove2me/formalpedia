-- Prove2me | Theorems.hex_4b.hex_bc.Thm_GroundTheory_LocalField_lowerIndex_lubinTateField
-- name    : GroundTheory.LocalField.lowerIndex_lubinTateField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:19:57.825156+00:00
-- url     : https://prove2.me/theorems/4bbc7024-0eed-5b87-8ec8-3dcbc6c95686
-- title:
--   Local Field: lower Index lubin Tate Field
-- statement:
--   The Local Field construction uses the lower Index lubin Tate Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorLubinTate.lean#L105-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorLubinTate.lean#L105-L168

import Mathlib
import Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_db.hex_90.Def_GroundTheory_LocalFields_SeparableClosureValuation
import Definitions.hex_4f.hex_29.Def_GroundTheory_LocalFields_Monogenic
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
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
open ValuativeRel IsDiscreteValuationRing GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}

theorem GroundTheory.LocalField.lowerIndex_lubinTateField (hf : IsLubinTateSeries π f) {n k : ℕ} (hk : k < n)
    (σ : lubinTateField Ω hπ hf n ≃ₐ[K] lubinTateField Ω hπ hf n) (u : 𝒪[K]ˣ)
    (hσ : lubinTateGalEquiv hπ hf n σ = unitsMk π n u) (hu : u ∈ unitFiltration K k)
    (hu' : u ∉ unitFiltration K (k + 1)) :
    lowerIndex K (lubinTateField Ω hπ hf n) σ = ((Nat.card 𝓀[K] ^ k : ℕ) : ℕ∞) := by sorry
