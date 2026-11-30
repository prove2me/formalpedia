-- Prove2me | Theorems.hex_99.hex_45.Thm_PI_EF_two_le_arg
-- name    : PI.EF.two_le_arg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:29:27.062614+00:00
-- url     : https://prove2.me/theorems/99453fc3-9252-4744-87a6-880b3b17f182
-- title:
--   EF: two le arg
-- statement:
--   The EF construction uses the two le arg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExplicitFormula/HalfLeNormLentCtr.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExplicitFormula/HalfLeNormLentCtr.lean#L17-L21

import Definitions.hex_ed.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LStructC
import Definitions.hex_66.hex_c9.Def_Formalism_PeriodIntegrals_ZerosWindowIn
import Definitions.hex_9d.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_HalfLeNormLentCtr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EF
open Complex Metric Filter Topology Set DirichletCharacter
variable {N : ℕ} [NeZero N]

theorem PI.EF.two_le_arg (N : ℕ) [NeZero N] (t : ℝ) : (2 : ℝ) ≤ N * (|t| + 2) := by sorry
