-- Prove2me | Theorems.hex_a4.hex_0e.Thm_PI_AmpRootHaarW_Fm_row
-- name    : PI.AmpRootHaarW.Fm_row
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:10.132725+00:00
-- url     : https://prove2.me/theorems/a40e069a-1758-5c66-a936-bf2998d88a76
-- title:
--   Amp Root Haar W: Fm row
-- statement:
--   The Amp Root Haar W construction uses the Fm row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean#L55-L69

import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Definitions.hex_4b.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}

theorem PI.AmpRootHaarW.Fm_row {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (c : Fin r) (j : Fin (r + 1)) : (Fm k r z * M) (eI k r c) j = M (Fin.castSucc c) j := by sorry
