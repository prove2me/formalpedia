-- Prove2me | Theorems.hex_7f.hex_37.Thm_PI_UnitaryGroupMassFormula_FinExtTop_mem_fracB
-- name    : PI.UnitaryGroupMassFormula.FinExtTop.mem_fracB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:09:20.005341+00:00
-- url     : https://prove2.me/theorems/7f370740-f814-4811-9b85-ee240118cd89
-- title:
--   Fin Ext Top: mem frac B
-- statement:
--   The Fin Ext Top construction uses the mem frac B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FiniteExtensionTopology/AddPreservesExpCongruence.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FiniteExtensionTopology/AddPreservesExpCongruence.lean#L16-L23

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

theorem PI.UnitaryGroupMassFormula.FinExtTop.mem_fracB {ϖ : O'} {i : ℕ} {x : FractionRing O'} :
    x ∈ fracB ϖ i ↔ ∃ c : O', x = algebraMap O' (FractionRing O') (c * ϖ ^ i) := by sorry
