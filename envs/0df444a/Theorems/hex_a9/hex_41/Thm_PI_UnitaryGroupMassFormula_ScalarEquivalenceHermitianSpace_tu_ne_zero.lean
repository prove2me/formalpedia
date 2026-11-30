-- Prove2me | Theorems.hex_a9.hex_41.Thm_PI_UnitaryGroupMassFormula_ScalarEquivalenceHermitianSpace_tu_ne_zero
-- name    : PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace.tu_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:29:50.09228+00:00
-- url     : https://prove2.me/theorems/a9415eac-429f-5800-8aa6-3b72d0290dac
-- title:
--   Scalar Equivalence Hermitian Space: tu ne zero
-- statement:
--   The Scalar Equivalence Hermitian Space construction uses the tu ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGenerators/ScalarEquivOfGen.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGenerators/ScalarEquivOfGen.lean#L23-L25

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_e7.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGenerators_ScalarEquivOfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.ScalPairs
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace.tu_ne_zero (D : D7) (u : D.what₂.Word) : ((Tu D u : ℕ) : D.host.E) ≠ 0 := by sorry
