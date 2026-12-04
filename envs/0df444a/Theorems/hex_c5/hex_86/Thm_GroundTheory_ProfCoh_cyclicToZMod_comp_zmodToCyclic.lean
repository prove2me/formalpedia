-- Prove2me | Theorems.hex_c5.hex_86.Thm_GroundTheory_ProfCoh_cyclicToZMod_comp_zmodToCyclic
-- name    : GroundTheory.ProfCoh.cyclicToZMod_comp_zmodToCyclic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:37:38.793146+00:00
-- url     : https://prove2.me/theorems/c5867632-d9ec-594c-abc9-760e30624ca4
-- title:
--   Prof Coh: cyclic To ZMod comp zmod To Cyclic
-- statement:
--   The Prof Coh construction uses the cyclic To ZMod comp zmod To Cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L266-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L266-L267

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] {n : ℕ} (D : Rep.{u} (ULift.{u} ℤ) G) (e : D ≃+ ZMod n)
  (htriv : ∀ (g : G) (d : D), D.ρ g d = d)

theorem GroundTheory.ProfCoh.cyclicToZMod_comp_zmodToCyclic : cyclicToZMod D e htriv ≫ zmodToCyclic D e htriv = 𝟙 D := by sorry
