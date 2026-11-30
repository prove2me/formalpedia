-- Prove2me | Theorems.hex_bc.hex_05.Thm_GroundTheory_ProfCoh_finiteEmbedAboveRep_comp_finiteProjAboveRep
-- name    : GroundTheory.ProfCoh.finiteEmbedAboveRep_comp_finiteProjAboveRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:21:52.516738+00:00
-- url     : https://prove2.me/theorems/bc05734f-dbfa-5bed-bae9-96f3c697e9e4
-- title:
--   Prof Coh: finite Embed Above Rep comp finite Proj Above Rep
-- statement:
--   The Prof Coh construction uses the finite Embed Above Rep comp finite Proj Above Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/Finite.lean#L112-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/Finite.lean#L112-L121

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_f5.hex_08.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrand
import Definitions.hex_12.hex_b2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_IsDiscreteRepCoindStabRep
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_c4.hex_48.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Finite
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
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.ProfCoh.finiteEmbedAboveRep_comp_finiteProjAboveRep :
    finiteEmbedAboveRep (L := L) v ≫ finiteProjAboveRep (L := L) v = 𝟙 _ := by sorry
