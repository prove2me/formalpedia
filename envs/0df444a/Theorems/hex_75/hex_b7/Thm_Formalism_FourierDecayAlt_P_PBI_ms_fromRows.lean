-- Prove2me | Theorems.hex_75.hex_b7.Thm_Formalism_FourierDecayAlt_P_PBI_ms_fromRows
-- name    : Formalism.FourierDecayAlt.P.PBI.ms_fromRows
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:01:39.640751+00:00
-- url     : https://prove2.me/theorems/75b7ce79-6f3c-5519-8ed5-38bf3cb8b428
-- title:
--   PBI: ms from Rows
-- statement:
--   The PBI construction uses the ms from Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L34-L39

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3 Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {m n : Type*} [Fintype m] [Fintype n]

theorem Formalism.FourierDecayAlt.P.PBI.ms_fromRows {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    {A : E → Matrix m₁ n ℂ} {B : E → Matrix m₂ n ℂ} (hA : MS A x) (hB : MS B x) :
    MS (fun y => Matrix.fromRows (A y) (B y)) x := by sorry
