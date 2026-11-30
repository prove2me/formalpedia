-- Prove2me | Theorems.hex_bc.hex_46.Thm_Formalism_L2_Th1_F2_im_pair
-- name    : Formalism.L2.Th1.F2.im_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:44:31.024903+00:00
-- url     : https://prove2.me/theorems/bc46d9eb-41a7-5830-a22b-d66d22a32708
-- title:
--   F2: im pair
-- statement:
--   The F2 construction uses the im pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/ThetaTranslationOperatorApply.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/ThetaTranslationOperatorApply.lean#L10-L17

import Definitions.hex_2b.hex_b8.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsTwoTorsionOffKernels
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions

theorem Formalism.L2.Th1.F2.im_pair (a b : ℂ) (m n p q : ℤ) :
    ((starRingEnd ℂ) ((m : ℂ) * a + (n : ℂ) * b) * ((p : ℂ) * a + (q : ℂ) * b)).im
      = ((m * q - n * p : ℤ) : ℝ) * ((starRingEnd ℂ) a * b).im := by sorry
