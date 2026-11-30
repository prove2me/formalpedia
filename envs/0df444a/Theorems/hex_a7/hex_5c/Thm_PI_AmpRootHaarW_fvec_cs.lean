-- Prove2me | Theorems.hex_a7.hex_5c.Thm_PI_AmpRootHaarW_fvec_cs
-- name    : PI.AmpRootHaarW.fvec_cs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:53:54.525495+00:00
-- url     : https://prove2.me/theorems/a75c7673-9700-5471-841c-86076d2c9311
-- title:
--   Amp Root Haar W: fvec cs
-- statement:
--   The Amp Root Haar W construction uses the fvec cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L59-L62

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}

theorem PI.AmpRootHaarW.fvec_cs (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r) : fvec k r z (Fin.castSucc c) = bvec (eI k r c) := by sorry
