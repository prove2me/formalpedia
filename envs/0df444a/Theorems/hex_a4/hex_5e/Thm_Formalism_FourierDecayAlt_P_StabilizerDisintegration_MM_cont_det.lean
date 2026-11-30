-- Prove2me | Theorems.hex_a4.hex_5e.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_MM_cont_det
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM.cont_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:25:29.396458+00:00
-- url     : https://prove2.me/theorems/a45ef965-fe13-5c5f-b7b7-5ab54790e809
-- title:
--   MM: cont det
-- statement:
--   The MM construction uses the cont det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasMOfCont.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasMOfCont.lean#L37-L38

import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_a7.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMOfCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {X : Type*} [MeasurableSpace X] {n : ℕ}

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM.cont_det : Continuous fun M : Fin n → Fin n → ℂ => (Matrix.of M).det := by sorry
