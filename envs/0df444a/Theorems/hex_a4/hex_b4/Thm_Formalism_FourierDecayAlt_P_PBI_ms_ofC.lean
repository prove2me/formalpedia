-- Prove2me | Theorems.hex_a4.hex_b4.Thm_Formalism_FourierDecayAlt_P_PBI_ms_ofC
-- name    : Formalism.FourierDecayAlt.P.PBI.ms_ofC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:05.680749+00:00
-- url     : https://prove2.me/theorems/a4b4534a-02d3-5ea4-8d37-fb236fc6d30c
-- title:
--   PBI: ms of C
-- statement:
--   The PBI construction uses the ms of C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartCoefficientHasCompactSupport.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartCoefficientHasCompactSupport.lean#L101-L104

import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
variable {k j ρ : ℕ}
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem Formalism.FourierDecayAlt.P.PBI.ms_ofC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {m n : ℕ}
    {f : E → (Fin m → Fin n → ℂ)} (hf : ContDiffAt ℝ ∞' f x) : MS (fun y => Matrix.of (f y)) x := by sorry
