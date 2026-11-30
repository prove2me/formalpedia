-- Prove2me | Theorems.hex_8f.hex_20.Thm_Formalism_FourierDecayAlt_P5_HerB_psiL_le_one
-- name    : Formalism.FourierDecayAlt.P5.HerB.psiL_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:54:30.765909+00:00
-- url     : https://prove2.me/theorems/8f200b99-1478-591a-a21c-4ce604b5acca
-- title:
--   Her B: psi L le one
-- statement:
--   The Her B construction uses the psi L le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZeroNotMemTsupportPsiL.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZeroNotMemTsupportPsiL.lean#L16-L21

import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

theorem Formalism.FourierDecayAlt.P5.HerB.psiL_le_one (n : ℕ) (c : ℂ) : |psiL n c| ≤ 1 := by sorry
