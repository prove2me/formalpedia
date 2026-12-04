-- Prove2me | Theorems.hex_a2.hex_8b.Thm_GroundTheory_ProfCoh_unitHom_tensorHom_zmodMulPairing
-- name    : GroundTheory.ProfCoh.unitHom_tensorHom_zmodMulPairing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:39:53.758484+00:00
-- url     : https://prove2.me/theorems/a28b5e81-aaa7-5fac-b213-0060ab3016be
-- title:
--   Prof Coh: unit Hom tensor Hom zmod Mul Pairing
-- statement:
--   The Prof Coh construction uses the unit Hom tensor Hom zmod Mul Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Induced.lean#L125-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Induced.lean#L125-L139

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
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {n : ℕ}
variable [NeZero n] (D' : Rep.{u} (ULift.{u} ℤ) H) [IsDiscreteRep D'] (hD : ∀ d : D', n • d = 0)
omit [TopologicalSpace H] [IsTopologicalGroup H] [IsDiscreteRep D']

theorem GroundTheory.ProfCoh.unitHom_tensorHom_zmodMulPairing (a : ZMod n) :
    (unitHom (zmodRep.{u} H n) (ULift.up a) (fun g => zmodRep_ρ_apply g _) ⊗ₘ 𝟙 D') ≫ zmodMulPairing n D' hD =
      (λ_ D').hom ≫ (a.val • 𝟙 D') := by sorry
