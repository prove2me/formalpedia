-- Prove2me | Theorems.hex_99.hex_f5.Thm_GroundTheory_ProfCoh_fixedToInvariants_mul
-- name    : GroundTheory.ProfCoh.fixedToInvariants_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:32:59.004858+00:00
-- url     : https://prove2.me/theorems/99f5849f-0e04-5e37-9549-fa999a39ee43
-- title:
--   Prof Coh: fixed To Invariants mul
-- statement:
--   The Prof Coh construction uses the fixed To Invariants mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L71-L73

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
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
omit [IsSepClosure K Ω]

theorem GroundTheory.ProfCoh.fixedToInvariants_mul (H : Subgroup Gal(Ω/K)) (u v : Abstract.fixedModule Ωˣ H) :
    fixedToInvariants H (u * v) = fixedToInvariants H u + fixedToInvariants H v := by sorry
