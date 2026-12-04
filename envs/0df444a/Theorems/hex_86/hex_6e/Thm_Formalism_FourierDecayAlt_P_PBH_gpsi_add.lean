-- Prove2me | Theorems.hex_86.hex_6e.Thm_Formalism_FourierDecayAlt_P_PBH_gpsi_add
-- name    : Formalism.FourierDecayAlt.P.PBH.gpsi_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:05:31.953024+00:00
-- url     : https://prove2.me/theorems/866e2469-f041-587d-9df4-53f1a46a6287
-- title:
--   PBH: gpsi add
-- statement:
--   The PBH construction uses the gpsi add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L286-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L286-L288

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

theorem Formalism.FourierDecayAlt.P.PBH.gpsi_add (β u v : ℂ) : G.psi β (u + v) = G.psi β u * G.psi β v := by sorry
