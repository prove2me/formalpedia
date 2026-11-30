-- Prove2me | Theorems.hex_c2.hex_87.Thm_Formalism_L2_SG_Pf_levelSubgroupNormalized_of_compact
-- name    : Formalism.L2.SG.Pf.levelSubgroupNormalized_of_compact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:40:35.58055+00:00
-- url     : https://prove2.me/theorems/c28784db-135f-5bd6-adc3-0d0f6ac888f3
-- title:
--   Pf: level Subgroup Normalized of compact
-- statement:
--   The Pf construction uses the level Subgroup Normalized of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L662-L689
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L662-L689

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence
variable {D : Formalism.BasicNotions.D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.levelSubgroupNormalized_of_compact (hK : AutKCompact) : X.LevelSubgroupNormalized := by sorry
