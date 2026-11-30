-- Prove2me | Theorems.hex_af.hex_81.Thm_GroundTheory_ProfCoh_unitsValuationSES_shortExact
-- name    : GroundTheory.ProfCoh.unitsValuationSES_shortExact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:34.590853+00:00
-- url     : https://prove2.me/theorems/af81724c-4372-46ef-bb10-999e2969d2c3
-- title:
--   Prof Coh: units Valuation SES short Exact
-- statement:
--   The Prof Coh construction uses the units Valuation SES short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/IntegerUnitsToUnitsHomApply.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/IntegerUnitsToUnitsHomApply.lean#L44-L49

import Mathlib
import Definitions.hex_4b.hex_d1.Def_GroundTheory_ProfiniteCohomology_GaloisModules_CoeGalRootsOfUnityHomApply
import Definitions.hex_76.hex_72.Def_GroundTheory_LocalFields_HerbrandLocalBase
import Definitions.hex_8a.hex_03.Def_GroundTheory_LocalFields_UnitsGalois
import Definitions.hex_a8.hex_51.Def_GroundTheory_TateCohomology_Characters
import Definitions.hex_45.hex_58.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_IntegerUnitsToUnitsHomApply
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
open CategoryTheory GroundTheory.LocalField ValuativeRel
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

theorem GroundTheory.ProfCoh.unitsValuationSES_shortExact : (unitsValuationSES K L).ShortExact := by sorry
