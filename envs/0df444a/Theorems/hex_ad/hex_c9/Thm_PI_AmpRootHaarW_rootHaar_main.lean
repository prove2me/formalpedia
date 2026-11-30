-- Prove2me | Theorems.hex_ad.hex_c9.Thm_PI_AmpRootHaarW_rootHaar_main
-- name    : PI.AmpRootHaarW.rootHaar_main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:38.661352+00:00
-- url     : https://prove2.me/theorems/adc94c1b-5834-5ebb-9aba-923bd0c887a0
-- title:
--   Amp Root Haar W: root Haar main
-- statement:
--   The Amp Root Haar W construction uses the root Haar main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/RootHaarMain.lean#L35-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/RootHaarMain.lean#L35-L125

import Definitions.hex_2c.hex_72.Def_Formalism_PeriodIntegrals_AmpRootH
import Definitions.hex_4b.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
import Definitions.hex_f2.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_RootHaarMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW

theorem PI.AmpRootHaarW.rootHaar_main : PI.AmpRootH.RootHaar := by sorry
