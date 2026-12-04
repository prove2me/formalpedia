-- Prove2me | Theorems.hex_9e.hex_3e.Thm_Formalism_FourierDecayAlt_P_PBH_lowV_inWb
-- name    : Formalism.FourierDecayAlt.P.PBH.lowV_inWb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:05:51.307313+00:00
-- url     : https://prove2.me/theorems/9e3e3569-acac-5115-a979-4df7e3acdb98
-- title:
--   PBH: low V in Wb
-- statement:
--   The PBH construction uses the low V in Wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L278-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L278-L284

import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.lowV_inWb {j' ρ' : ℕ} (z : Fin (2 * (j' + ρ') + k + 1) → ℂ) (hz : inWb k (j' + ρ') z) :
    inWb k ρ' (U.lowV k j' ρ' z) := by sorry
