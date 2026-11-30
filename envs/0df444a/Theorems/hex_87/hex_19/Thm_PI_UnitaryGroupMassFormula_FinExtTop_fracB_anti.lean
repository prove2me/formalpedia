-- Prove2me | Theorems.hex_87.hex_19.Thm_PI_UnitaryGroupMassFormula_FinExtTop_fracB_anti
-- name    : PI.UnitaryGroupMassFormula.FinExtTop.fracB_anti
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:58:40.946624+00:00
-- url     : https://prove2.me/theorems/8719c760-ae2d-4ea3-ac93-e294805866d2
-- title:
--   Fin Ext Top: frac B anti
-- statement:
--   The Fin Ext Top construction uses the frac B anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FiniteExtensionTopology/AddPreservesExpCongruence.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FiniteExtensionTopology/AddPreservesExpCongruence.lean#L34-L38

import Definitions.hex_3b.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_Imports
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FinExtTop
open PI.FinExtTop Topology Filter
variable {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']

theorem PI.UnitaryGroupMassFormula.FinExtTop.fracB_anti (ϖ : O') {i j : ℕ} (h : i ≤ j) : fracB ϖ j ≤ fracB ϖ i := by sorry
