-- Prove2me | Theorems.hex_d2.hex_ae.Thm_DiscreteGroups_sglob_DzType_Kon_sum_fo_mul
-- name    : DiscreteGroups.sglob.DzType.Kon.sum_fo_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:36:46.25706+00:00
-- url     : https://prove2.me/theorems/d2ae2a92-83bd-5ec6-8beb-c10dec57e6d5
-- title:
--   Kon: sum fo mul
-- statement:
--   The Kon construction uses the sum fo mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKOrb.lean#L39-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzKOrb.lean#L39-L54

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_eb.hex_de.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKOrb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.Published
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem DiscreteGroups.sglob.DzType.Kon.sum_fo_mul (g n : ℕ) (θ θ' : Kˣ →* ℂˣ) :
    ∑ z : Kˣ, fo g n θ z * fo g n θ' z⁻¹ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if θ ^ g ^ i = θ' ^ g ^ j then (Fintype.card Kˣ : ℂ) else 0 := by sorry
