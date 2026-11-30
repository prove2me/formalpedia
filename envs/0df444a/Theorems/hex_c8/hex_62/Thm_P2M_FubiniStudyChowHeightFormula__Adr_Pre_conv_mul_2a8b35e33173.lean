-- Prove2me | Theorems.hex_c8.hex_62.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_conv_mul_2a8b35e33173
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Pre_conv_mul_2a8b35e33173
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:06.846124+00:00
-- url     : https://prove2.me/theorems/c862ae6f-9423-5e14-9041-eecc54cb2061
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Pre conv mul 2a8b35e33173: P2 M Fubini Study Chow Height Formula  Adr Pre conv mul 2a8b35e33173
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Pre conv mul 2a8b35e33173 construction uses the P2 M Fubini Study Chow Height Formula  Adr Pre conv mul 2a8b35e33173 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/DpSplit.lean#L16-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/DpSplit.lean#L16-L63

import Mathlib
import Definitions.hex_19.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompAdd
import Definitions.hex_b3.hex_e6.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open FubiniStudyChowHeightFormula₂.Adr.Pre
open GlobalTheory.PDA.Model TensorProduct

theorem P2M_FubiniStudyChowHeightFormula__Adr_Pre_conv_mul_2a8b35e33173 {B : Type} [CommRing B] (c c' : ℕ → B) (h0 : c 0 = 1)
    (hm : ∀ m n, c m * c n = ((m + n).choose m : B) * c (m + n)) (h0' : c' 0 = 1)
    (hm' : ∀ m n, c' m * c' n = ((m + n).choose m : B) * c' (m + n)) (m n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, c p.1 * c' p.2) *
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c p.1 * c' p.2) =
      ((m + n).choose m : B) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + n), c p.1 * c' p.2 := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Pre».«conv_mul» := P2M_FubiniStudyChowHeightFormula__Adr_Pre_conv_mul_2a8b35e33173
