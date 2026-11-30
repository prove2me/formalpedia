-- Prove2me | Theorems.hex_61.hex_21.Thm_Formalism_FourierDecayAlt_TL_base_parameters_truncation_word
-- name    : Formalism.FourierDecayAlt.TL.base_parameters_truncation_word
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:28:09.242989+00:00
-- url     : https://prove2.me/theorems/6121c7a7-46b7-59a2-9dca-96541a088dd1
-- title:
--   TL: base parameters truncation word
-- statement:
--   The TL construction uses the base parameters truncation word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TLPlanAsm.lean#L162-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TLPlanAsm.lean#L162-L180

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_b5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLPlanAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Finset MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.TL.base_parameters_truncation_word : KB.CutWord P0 0 [(true, 0)] ∧ (0 : ℂ) ∉ {Y : ℂ | ∀ ρ : M.Ty P0, M.xC P0 ρ Y ≠ 0} := by sorry
