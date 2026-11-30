-- Prove2me | Theorems.hex_b3.hex_0f.Thm_PI_UnitaryGroupMassFormula_FinExtTop_torsionFree_pi_matrix
-- name    : PI.UnitaryGroupMassFormula.FinExtTop.torsionFree_pi_matrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:29:08.622257+00:00
-- url     : https://prove2.me/theorems/b30ff5c7-3ce5-44c2-b6eb-68aa4dfd34a4
-- title:
--   Fin Ext Top: torsion Free pi matrix
-- statement:
--   The Fin Ext Top construction uses the torsion Free pi matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FiniteExtensionTopology/ExpCongruenceExtendsToSum.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FiniteExtensionTopology/ExpCongruenceExtendsToSum.lean#L9-L18

import Definitions.hex_3b.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_Imports
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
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
open PI.FinExtTop

theorem PI.UnitaryGroupMassFormula.FinExtTop.torsionFree_pi_matrix (O' : Type) [CommRing O'] [IsDomain O'] (X' d : Type) [Fintype d]
    [DecidableEq d] : Module.IsTorsionFree O' (X' → Matrix d d (FractionRing O')) := by sorry
