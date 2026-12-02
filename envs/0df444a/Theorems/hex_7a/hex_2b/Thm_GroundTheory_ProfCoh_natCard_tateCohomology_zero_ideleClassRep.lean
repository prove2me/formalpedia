-- Prove2me | Theorems.hex_7a.hex_2b.Thm_GroundTheory_ProfCoh_natCard_tateCohomology_zero_ideleClassRep
-- name    : GroundTheory.ProfCoh.natCard_tateCohomology_zero_ideleClassRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:11:53.083553+00:00
-- url     : https://prove2.me/theorems/7a2be734-5881-5974-bb9c-745f1d9e55a8
-- title:
--   Prof Coh: nat Card tate Cohomology zero idele Class Rep
-- statement:
--   The Prof Coh construction uses the nat Card tate Cohomology zero idele Class Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelCyclic.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelCyclic.lean#L15-L19

import Mathlib
import Definitions.hex_fe.hex_c0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelDefs
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Definitions.hex_47.hex_7f.Def_GroundTheory_TateCohomology_HerbrandTate
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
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
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.ProfCoh.natCard_tateCohomology_zero_ideleClassRep (σ : Gal(L/K))
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    Nat.card (tateCohomology (ideleClassRep K L) 0) = finrank K L := by sorry
