-- Prove2me | Theorems.hex_68.hex_1d.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_sqrt_sq
-- name    : Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas.sqrt_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:23:09.893252+00:00
-- url     : https://prove2.me/theorems/681d39a0-bdd1-55f3-a1cd-bfe5ba01184a
-- title:
--   Gram Frame Multiplicativity Lemmas: sqrt sq
-- statement:
--   The Gram Frame Multiplicativity Lemmas construction uses the sqrt sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MulRing.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MulRing.lean#L23-L27

import Definitions.hex_e7.hex_b9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementB
import Definitions.hex_f4.hex_3f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MulRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas

theorem Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas.sqrt_sq (d : ℕ) :
    (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) = -(d : ℂ) := by sorry
