-- Prove2me | Theorems.hex_9f.hex_96.Thm_P2M_GroundTheory_ProfCoh_dualityMap___9cae79d4c788
-- name    : P2M_GroundTheory_ProfCoh_dualityMap___9cae79d4c788
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:46.119607+00:00
-- url     : https://prove2.me/theorems/9f967164-ff28-53f4-ad0a-e60f0c311924
-- title:
--   P2 M Ground Theory Prof Coh duality Map   9cae79d4c788: P2 M Ground Theory Prof Coh duality Map   9cae79d4c788
-- statement:
--   The P2 M Ground Theory Prof Coh duality Map   9cae79d4c788 construction uses the P2 M Ground Theory Prof Coh duality Map   9cae79d4c788 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Devissage.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Devissage.lean#L47-L60

import Mathlib
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D] {n : ℕ} {t : cohomology D 2 →+ ZMod n}

theorem P2M_GroundTheory_ProfCoh_dualityMap___9cae79d4c788 {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)} [IsDiscreteRep S.X₁]
    [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃] [Finite S.X₁] [Finite S.X₂] [Finite S.X₃]
    (hS : S.ShortExact) (hT : (dualShortComplex D S).ShortExact) (x : cohomology S.X₃ 0)
    (y : cohomology (dualRep D S.X₁) 1) :
    dualityMap D (rfl : 1 + 1 = 2) t S.X₁ ((δ hS 0 1 rfl).hom x) y =
      -dualityMap D (rfl : 0 + 2 = 2) t S.X₃ x ((δ hT 1 2 rfl).hom y) := by sorry

alias «GroundTheory».«ProfCoh».«dualityMap_δ» := P2M_GroundTheory_ProfCoh_dualityMap___9cae79d4c788
