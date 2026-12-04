-- Prove2me | Theorems.hex_5e.hex_dd.Thm_Formalism_FourierDecayAlt_P_PBH_cont_dltQ
-- name    : Formalism.FourierDecayAlt.P.PBH.cont_dltQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:48:54.062563+00:00
-- url     : https://prove2.me/theorems/5edd8979-6da7-52a7-9092-4c405c31fac6
-- title:
--   PBH: cont dlt Q
-- statement:
--   The PBH construction uses the cont dlt Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean#L196-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean#L196-L202

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.cont_dltQ (b : Bq k j ρ) :
    Continuous (fun q : (Fin (2 * ρ + k + 1) → Fin j → ℂ) × (Fin j → ℂ) => dltQ b q.1 q.2) := by sorry
