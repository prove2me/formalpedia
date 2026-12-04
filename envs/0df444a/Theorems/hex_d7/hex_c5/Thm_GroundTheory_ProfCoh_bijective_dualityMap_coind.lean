-- Prove2me | Theorems.hex_d7.hex_c5.Thm_GroundTheory_ProfCoh_bijective_dualityMap_coind
-- name    : GroundTheory.ProfCoh.bijective_dualityMap_coind
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:39:16.710505+00:00
-- url     : https://prove2.me/theorems/d7c59a80-586b-510a-a1c3-865056d76a5b
-- title:
--   Prof Coh: bijective duality Map coind
-- statement:
--   The Prof Coh construction uses the bijective duality Map coind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Induced.lean#L242-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Induced.lean#L242-L298

import Mathlib
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_fa.hex_00.Def_GroundTheory_ProfiniteCohomology_CupProducts_CohomologyMapRightUnitorCupUnitClass
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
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
variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
variable [CompactSpace Γ] {n : ℕ} [NeZero n]

theorem GroundTheory.ProfCoh.bijective_dualityMap_coind (D : Rep.{u} (ULift.{u} ℤ) Γ) [IsDiscreteRep D]
    (hD : Nonempty (D ≃+ ZMod n)) (t : cohomology D 2 →+ ZMod n) (W : OpenSubgroup Γ)
    (hT : Function.Bijective (t.comp (cohomologyCores W D 2).hom.toAddMonoidHom))
    (hP : IsPerfectPairing (bilinAddHom (cupPairing (zmodMulPairing n
      (Rep.res (W : Subgroup Γ).subtype D) (nsmul_eq_zero_of_nonempty_addEquiv hD))
      (show 1 + 1 = 2 from rfl))) (t.comp (cohomologyCores W D 2).hom.toAddMonoidHom))
    {r s : ℕ} (h : r + s = 2) (hr : r ≤ 1) :
    Function.Bijective (dualityMap D h t
      (Rep.coind (W : Subgroup Γ).subtype (zmodRep.{u} (W : Subgroup Γ) n))) := by sorry
