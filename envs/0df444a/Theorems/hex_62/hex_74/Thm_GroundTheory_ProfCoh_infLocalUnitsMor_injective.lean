-- Prove2me | Theorems.hex_62.hex_74.Thm_GroundTheory_ProfCoh_infLocalUnitsMor_injective
-- name    : GroundTheory.ProfCoh.infLocalUnitsMor_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:58.677871+00:00
-- url     : https://prove2.me/theorems/62746f57-01f8-5ead-804d-ba5cad32a367
-- title:
--   Prof Coh: inf Local Units Mor injective
-- statement:
--   The Prof Coh construction uses the inf Local Units Mor injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfColimit.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfColimit.lean#L35-L40

import Mathlib
import Definitions.hex_bb.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfRange
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_4e.hex_d1.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfColimit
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
open CategoryTheory IsDedekindDomain NumberField IntermediateField GroundTheory.Global
  GroundTheory.Global.SemiLocal FiniteSubfield
open scoped Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
variable (F : FiniteSubfield) [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]

theorem GroundTheory.ProfCoh.infLocalUnitsMor_injective : Function.Injective (infLocalUnitsMor ι F).hom := by sorry
