-- Prove2me | Theorems.hex_b4.hex_3a.Thm_amplifier_root_haar
-- name    : amplifier_root_haar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:19:39.457865+00:00
-- url     : https://prove2.me/theorems/b43a98d7-10b8-5360-a268-70a28902ae66
-- title:
--   amplifier root haar: amplifier root haar
-- statement:
--   The amplifier root haar construction uses the amplifier root haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpRootHaar.lean#L4-L4
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpRootHaar.lean#L4-L4

import Definitions.hex_2c.hex_72.Def_Formalism_PeriodIntegrals_AmpRootH
import Definitions.hex_f2.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_RootHaarMain
import Definitions.hex_86.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRootHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem amplifier_root_haar : PI.AmpRootH.RootHaar := by sorry
