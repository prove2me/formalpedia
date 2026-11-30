-- Prove2me | Theorems.hex_c3.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_submatrix
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.ms_submatrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:36:51.181909+00:00
-- url     : https://prove2.me/theorems/c3c602ef-4155-5b45-ac67-b284d2fd9c40
-- title:
--   Sm: ms submatrix
-- statement:
--   The Sm construction uses the ms submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L59-L60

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m n : Type*} [Fintype m] [Fintype n]

theorem Formalism.FourierDecayAlt.P.PBI.Sm.ms_submatrix {m' n' : Type*} [Fintype m'] [Fintype n'] {f : E → Matrix m n ℂ} (hf : MS f x)
    (e1 : m' → m) (e2 : n' → n) : MS (fun y => (f y).submatrix e1 e2) x := by sorry
