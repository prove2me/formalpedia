-- Prove2me | Theorems.hex_71.hex_b6.Thm_GroundTheory_ProfCoh_GLevel_le_def
-- name    : GroundTheory.ProfCoh.GLevel.le_def
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:50:24.294486+00:00
-- url     : https://prove2.me/theorems/71b6fe05-f360-51f5-8240-33ec160243e3
-- title:
--   GLevel: le def
-- statement:
--   The GLevel construction uses the le def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/NormalFixingSubgroupGaloisClosure.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/NormalFixingSubgroupGaloisClosure.lean#L36-L36

import Mathlib
import Definitions.hex_19.hex_1a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Invariants
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_3e.hex_91.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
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
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)
open GroundTheory.ProfCoh.GLevel
variable {K}

theorem GroundTheory.ProfCoh.GLevel.le_def {p q : GLevel K} : p ≤ q ↔ p.1 ≤ q.1 := by sorry
