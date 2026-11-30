-- Prove2me | Theorems.hex_73.hex_73.Thm_Formalism_FourierDecayAlt_P_C2x7_N_sub_S
-- name    : Formalism.FourierDecayAlt.P.C2x7.N_sub_S
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T16:08:12.905752+00:00
-- url     : https://prove2.me/theorems/737345eb-9ee6-4a27-9bc6-06fb04210927
-- title:
--   C2x7: N sub S
-- statement:
--   The C2x7 construction uses the N sub S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearChangeOfVariablesBis.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearChangeOfVariablesBis.lean#L15-L16

import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_92.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearChangeOfVariablesBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.C2x7
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.C2x7.N_sub_S {z : Fin (2 * r + k + 1) → ℂ} {n : B.Mat k r} (hn : n ∈ Nset k r) : n ∈ Sset k r z := by sorry
