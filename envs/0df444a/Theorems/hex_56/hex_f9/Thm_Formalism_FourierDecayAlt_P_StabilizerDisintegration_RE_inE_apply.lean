-- Prove2me | Theorems.hex_56.hex_f9.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_inE_apply
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.inE_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:26:56.940117+00:00
-- url     : https://prove2.me/theorems/56f9363c-40c0-50b2-a15a-900be9110e5d
-- title:
--   RE: in E apply
-- statement:
--   The RE construction uses the in E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RearrApply.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RearrApply.lean#L17-L17

import Definitions.hex_f3.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdRearrange
import Definitions.hex_03.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.inE_apply (p : α × (β × γ)) : inE p = (p.2.1, (p.1, p.2.2)) := by sorry
