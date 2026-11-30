-- Prove2me | Theorems.hex_cc.hex_1a.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_pairMaj_nonneg
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.pairMaj_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:55:49.091338+00:00
-- url     : https://prove2.me/theorems/cc1a4ffc-7168-5f85-b356-f40871043ce1
-- title:
--   Amp DDPf: pair Maj nonneg
-- statement:
--   The Amp DDPf construction uses the pair Maj nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/FlipOneTwo.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/FlipOneTwo.lean#L16-L18

import Definitions.hex_67.hex_2e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_ProductFirstParts
import Definitions.hex_ad.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_FlipOneTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.B7.properFD

theorem Formalism.MainNotions.S.Pv.AmpDDPf.pairMaj_nonneg (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (b : ℝ) (p : PairSp k r) :
    0 ≤ Formalism.MainNotions.S.Pv.AmpDD.pairMaj γ b p := by sorry
