-- Prove2me | Theorems.hex_d8.hex_97.Thm_Formalism_L2_SG_Pf_QuotMeasExists_isClosed_Hs
-- name    : Formalism.L2.SG.Pf.QuotMeasExists.isClosed_Hs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:55:10.218317+00:00
-- url     : https://prove2.me/theorems/d8976a85-5e23-4328-9f1b-62ecda550680
-- title:
--   Quot Meas Exists: is Closed Hs
-- statement:
--   The Quot Meas Exists construction uses the is Closed Hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/QuotMeasExists.lean#L119-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/QuotMeasExists.lean#L119-L120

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
variable (G S : Set (Matrix (Fin m) (Fin m) ℂ)) [hG : Fact (PI.IsMatGroup G)]

theorem Formalism.L2.SG.Pf.QuotMeasExists.isClosed_Hs (hS : PI.IsMatGroup S) (hSG : S ⊆ G) : IsClosed (Hs G S hS hSG : Set (Gt G)) := by sorry
