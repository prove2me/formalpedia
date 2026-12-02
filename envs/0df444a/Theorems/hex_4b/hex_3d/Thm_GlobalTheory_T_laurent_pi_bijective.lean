-- Prove2me | Theorems.hex_4b.hex_3d.Thm_GlobalTheory_T_laurent_pi_bijective
-- name    : GlobalTheory.T.laurent_pi_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:37:09.47435+00:00
-- url     : https://prove2.me/theorems/4b3d8483-5448-5681-998e-8b28006a0e8a
-- title:
--   T: laurent pi bijective
-- statement:
--   The T construction uses the laurent pi bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentPiBijective.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentPiBijective.lean#L7-L8

import Mathlib
import Definitions.hex_5e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PropFTopHolds
import Mathlib
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_29.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentPiBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC.GmStep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.laurent_pi_bijective : ∀ (n : ℕ) (B : Fin n → Type) [∀ j, CommRing (B j)], Function.Bijective (Pi.ringHom (fun j => laurentMap (Pi.evalRingHom B j)) : LaurentPolynomial (∀ j, B j) →+* ∀ j, LaurentPolynomial (B j)) := by sorry
