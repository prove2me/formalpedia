-- Prove2me | Theorems.hex_b2.hex_dd.Thm_Formalism_L2_SG_Pf_QuotMeasExists_continuous_mulQ
-- name    : Formalism.L2.SG.Pf.QuotMeasExists.continuous_mulQ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:54:50.46766+00:00
-- url     : https://prove2.me/theorems/b2dd4e5a-8577-42c8-bc83-d6cf0d1718b9
-- title:
--   Quot Meas Exists: continuous mul Q
-- statement:
--   The Quot Meas Exists construction uses the continuous mul Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/QuotMeasExists.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/QuotMeasExists.lean#L128-L130

import Mathlib
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.QuotMeasExists
variable {m : ℕ}
variable {G S : Set (Matrix (Fin m) (Fin m) ℂ)}

theorem Formalism.L2.SG.Pf.QuotMeasExists.continuous_mulQ :
    Continuous fun p : PI.MtM m × PI.MtM m => (fun i j => (Matrix.of p.1 * Matrix.of p.2) i j : PI.MtM m) := by sorry
