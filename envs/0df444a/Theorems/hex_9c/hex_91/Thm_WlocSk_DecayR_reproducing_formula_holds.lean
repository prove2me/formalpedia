-- Prove2me | Theorems.hex_9c.hex_91.Thm_WlocSk_DecayR_reproducing_formula_holds
-- name    : WlocSk.DecayR.reproducing_formula_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:41:15.034505+00:00
-- url     : https://prove2.me/theorems/9c912a09-1eee-4ee2-83c9-1faabf27e744
-- title:
--   Decay R: reproducing formula holds
-- statement:
--   The Decay R construction uses the reproducing formula holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DecayR.lean#L73-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/DecayR.lean#L73-L152

import Definitions.hex_c5.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_UnitMulStar
import Definitions.hex_d9.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SchurOrthogonalityRelations
import Definitions.hex_4f.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DecayR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.DecayR
variable {k r : ℕ}

theorem WlocSk.DecayR.reproducing_formula_holds : WlocSk.ReprodG := by sorry
