-- Prove2me | Theorems.hex_56.hex_b2.Thm_GroundTheory_ProfCoh_exists_cocycle_map_f_eq_d
-- name    : GroundTheory.ProfCoh.exists_cocycle_map_f_eq_d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:04.731516+00:00
-- url     : https://prove2.me/theorems/56b2ab93-24a1-5caa-923e-6783339a9be3
-- title:
--   Prof Coh: exists cocycle map f eq d
-- statement:
--   The Prof Coh construction uses the exists cocycle map f eq d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean#L57-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean#L57-L81

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃]

theorem GroundTheory.ProfCoh.exists_cocycle_map_f_eq_d (hS : S.ShortExact) {i : ℕ} (j : ℕ)
    (x₃ : cocycles S.X₃ i) (x₂ : (cochainsComplex S.X₂).X i)
    (hx₂ : (cochainsMap S.g).f i x₂ = cocycleι S.X₃ i x₃) :
    ∃ x₁ : cocycles S.X₁ j, (cochainsMap S.f).f j (cocycleι S.X₁ j x₁) =
      (cochainsComplex S.X₂).d i j x₂ := by sorry
