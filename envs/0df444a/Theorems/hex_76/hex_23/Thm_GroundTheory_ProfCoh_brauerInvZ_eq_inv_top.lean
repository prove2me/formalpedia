-- Prove2me | Theorems.hex_76.hex_23.Thm_GroundTheory_ProfCoh_brauerInvZ_eq_inv_top
-- name    : GroundTheory.ProfCoh.brauerInvZ_eq_inv_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:32:45.829488+00:00
-- url     : https://prove2.me/theorems/7623dd7a-4628-574d-9448-55d0612b277f
-- title:
--   Prof Coh: brauer Inv Z eq inv top
-- statement:
--   The Prof Coh construction uses the brauer Inv Z eq inv top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L20-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L20-L48

import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime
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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]

theorem GroundTheory.ProfCoh.brauerInvZ_eq_inv_top (x : cohomology (galUnitsZ K Ω) 2) :
    brauerInvZ K Ω x = (localClassFormationZ K Ω).inv ⊤
      ((cohomologyRes (galUnitsZ K Ω) ((⊤ : OpenSubgroup Gal(Ω/K)) : Subgroup Gal(Ω/K)) 2).hom x) := by sorry
