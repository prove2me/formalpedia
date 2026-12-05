-- Prove2me | Theorems.hex_87.hex_1d.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_opNorm_pi__le_f3e5741f45f1
-- name    : P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_opNorm_pi__le_f3e5741f45f1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:44.048036+00:00
-- url     : https://prove2.me/theorems/871d5ce5-7d3f-5771-828e-5e84ada32354
-- title:
--   P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas op Norm pi  le f3e5741f45f1: P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas op Norm pi  le f3e5741f45f1
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas op Norm pi  le f3e5741f45f1 construction uses the P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas op Norm pi  le f3e5741f45f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpNormPiLe.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpNormPiLe.lean#L28-L29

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

theorem P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_opNorm_pi__le_f3e5741f45f1 (Bs : B.RealPlaceData k ρ Wp Wq) {h : B.Mat k ρ} (hh : h ∈ UWset k ρ Bs.z') : ‖Bs.π' h‖ ≤ 1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LeftFubiniLemmas».«opNorm_pi'_le» := P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_opNorm_pi__le_f3e5741f45f1
