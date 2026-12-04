-- Prove2me | Theorems.hex_6f.hex_73.Thm_GroundTheory_ProfCoh_galFixedFieldEquivOpen_symm_apply
-- name    : GroundTheory.ProfCoh.galFixedFieldEquivOpen_symm_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:35:26.482926+00:00
-- url     : https://prove2.me/theorems/6f73bf38-2186-5697-ae8e-407a2ada70a5
-- title:
--   Prof Coh: gal Fixed Field Equiv Open symm apply
-- statement:
--   The Prof Coh construction uses the gal Fixed Field Equiv Open symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L128-L131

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
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

theorem GroundTheory.ProfCoh.galFixedFieldEquivOpen_symm_apply (U : OpenSubgroup Gal(Ω/K)) (σ : (U : Subgroup Gal(Ω/K)))
    (x : Ω) : ((galFixedFieldEquivOpen U).symm σ) x = (σ : Gal(Ω/K)) x := by sorry
