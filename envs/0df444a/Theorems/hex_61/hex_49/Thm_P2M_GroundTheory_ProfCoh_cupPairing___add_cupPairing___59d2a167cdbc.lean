-- Prove2me | Theorems.hex_61.hex_49.Thm_P2M_GroundTheory_ProfCoh_cupPairing___add_cupPairing___59d2a167cdbc
-- name    : P2M_GroundTheory_ProfCoh_cupPairing___add_cupPairing___59d2a167cdbc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:49.452286+00:00
-- url     : https://prove2.me/theorems/6149837c-7882-5c56-8016-4178fcbeed93
-- title:
--   P2 M Ground Theory Prof Coh cup Pairing   add cup Pairing   59d2a167cdbc: P2 M Ground Theory Prof Coh cup Pairing   add cup Pairing   59d2a167cdbc
-- statement:
--   The P2 M Ground Theory Prof Coh cup Pairing   add cup Pairing   59d2a167cdbc construction uses the P2 M Ground Theory Prof Coh cup Pairing   add cup Pairing   59d2a167cdbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/DeltaPairing.lean#L45-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/DeltaPairing.lean#L45-L93

import Mathlib
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {S T : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃] [IsDiscreteRep T.X₁] [IsDiscreteRep T.X₂] [IsDiscreteRep T.X₃]
  {C : Rep.{u} k G} [IsDiscreteRep C]
  (μ₁ : S.X₁ ⊗ T.X₃ ⟶ C) (μ₂ : S.X₂ ⊗ T.X₂ ⟶ C) (μ₃ : S.X₃ ⊗ T.X₁ ⟶ C)

theorem P2M_GroundTheory_ProfCoh_cupPairing___add_cupPairing___59d2a167cdbc (h₁₂ : (S.f ⊗ₘ 𝟙 T.X₂) ≫ μ₂ = (𝟙 S.X₁ ⊗ₘ T.g) ≫ μ₁)
    (h₂₃ : (𝟙 S.X₂ ⊗ₘ T.f) ≫ μ₂ = (S.g ⊗ₘ 𝟙 T.X₁) ≫ μ₃) (hS : S.ShortExact) (hT : T.ShortExact)
    {p p' q q' n : ℕ} (hp : p + 1 = p') (hq : q + 1 = q') (h₁ : p' + q = n) (h₃ : p + q' = n)
    (x : cohomology S.X₃ p) (y : cohomology T.X₃ q) :
    cupPairing μ₁ h₁ (δ hS p p' hp x) y + (-1 : k) ^ p • cupPairing μ₃ h₃ x (δ hT q q' hq y) =
      0 := by sorry

alias «GroundTheory».«ProfCoh».«cupPairing_δ_add_cupPairing_δ» := P2M_GroundTheory_ProfCoh_cupPairing___add_cupPairing___59d2a167cdbc
