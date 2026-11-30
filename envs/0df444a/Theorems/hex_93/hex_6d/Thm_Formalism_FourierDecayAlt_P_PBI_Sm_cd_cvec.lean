-- Prove2me | Theorems.hex_93.hex_6d.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_cvec
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.cd_cvec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:11:51.703919+00:00
-- url     : https://prove2.me/theorems/936d9894-3ce6-546a-a346-685b8850c073
-- title:
--   Sm: cd cvec
-- statement:
--   The Sm construction uses the cd cvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L237-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L237-L243

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBI.Sm.cd_cvec {k : ℕ} (z' ν' : Fin (2 * r + k + 1) → ℂ) {c : E → Co r} (hc : ContDiffAt ℝ ∞' c x)
    (l : Fin (2 * r + k + 1)) : ContDiffAt ℝ ∞' (fun y => cvec k z' ν' (c y) l) x := by sorry
