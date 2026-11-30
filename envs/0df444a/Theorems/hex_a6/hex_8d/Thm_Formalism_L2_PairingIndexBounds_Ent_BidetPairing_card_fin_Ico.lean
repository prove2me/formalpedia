-- Prove2me | Theorems.hex_a6.hex_8d.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_card_fin_Ico
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.card_fin_Ico
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:22:32.154057+00:00
-- url     : https://prove2.me/theorems/a68d044f-c86d-5f30-9563-6eab9a0f9f0c
-- title:
--   Bidet Pairing: card fin Ico
-- statement:
--   The Bidet Pairing construction uses the card fin Ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L95-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L95-L102

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.card_fin_Ico (c a b : ℕ) (hb : b ≤ c) :
    (Finset.univ.filter fun k : Fin c => a ≤ k.val ∧ k.val < b).card = b - a := by sorry
