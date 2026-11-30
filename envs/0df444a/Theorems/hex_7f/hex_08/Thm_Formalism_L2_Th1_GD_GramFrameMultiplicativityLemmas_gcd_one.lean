-- Prove2me | Theorems.hex_7f.hex_08.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_gcd_one
-- name    : Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas.gcd_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:25:04.320659+00:00
-- url     : https://prove2.me/theorems/7f088151-76c6-5225-80f1-c46a4c253cab
-- title:
--   Gram Frame Multiplicativity Lemmas: gcd one
-- statement:
--   The Gram Frame Multiplicativity Lemmas construction uses the gcd one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MulRing.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/MulRing.lean#L41-L61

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

theorem Formalism.L2.Th1.GD.GramFrameMultiplicativityLemmas.gcd_one {a : ℕ} {b c : ℤ} {d : ℕ} (hOK : CmOK a b c d) :
    Int.gcd (a : ℤ) (Int.gcd b c : ℤ) = 1 := by sorry
