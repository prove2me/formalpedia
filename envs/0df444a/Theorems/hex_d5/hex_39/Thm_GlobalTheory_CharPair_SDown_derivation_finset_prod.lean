-- Prove2me | Theorems.hex_d5.hex_39.Thm_GlobalTheory_CharPair_SDown_derivation_finset_prod
-- name    : GlobalTheory.CharPair.SDown.derivation_finset_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:08:39.496483+00:00
-- url     : https://prove2.me/theorems/d53976dd-eaa5-5bf7-8988-18c76c6b3b74
-- title:
--   SDown: derivation finset prod
-- statement:
--   The SDown construction uses the derivation finset prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedLower.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FischerPairingAdjointMixedLower.lean#L24-L40

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.SDown

theorem GlobalTheory.CharPair.SDown.derivation_finset_prod {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {ι : Type*} [DecidableEq ι]
    (D : Derivation R A A) (f : ι → A) (s : Finset ι) :
    D (∏ j ∈ s, f j) = ∑ i ∈ s, ∏ j ∈ s, Function.update f i (D (f i)) j := by sorry
