-- Prove2me | Theorems.hex_93.hex_93.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_opNorm_pi_le
-- name    : Formalism.FourierDecayAlt.P.LeftFubiniLemmas.opNorm_pi_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:12:01.278004+00:00
-- url     : https://prove2.me/theorems/9393426a-e9d3-5d5d-826c-64210c0b023e
-- title:
--   Left Fubini Lemmas: op Norm pi le
-- statement:
--   The Left Fubini Lemmas construction uses the op Norm pi le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpNormPiLe.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpNormPiLe.lean#L25-L26

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_36.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpNormPiLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.LeftFubiniLemmas.opNorm_pi_le (Bs : B.RealPlaceData k ρ Wp Wq) {h : B.Mat k ρ} (hh : h ∈ UWset k ρ Bs.z) : ‖Bs.π h‖ ≤ 1 := by sorry
