-- Prove2me | Theorems.hex_51.hex_ff.Thm_GlobalTheory_ThetaFacCompl_q_zero_left
-- name    : GlobalTheory.ThetaFacCompl.q_zero_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:04:33.494513+00:00
-- url     : https://prove2.me/theorems/51ff71d1-2034-5e0e-9f08-75cce1b9012b
-- title:
--   Theta Fac Compl: q zero left
-- statement:
--   The Theta Fac Compl construction uses the q zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOfMemSpanImage.lean#L14-L17

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacCompl
open scoped ComplexConjugate
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (Z : Submodule ℂ M) (q : M → M → ℂ)

theorem GlobalTheory.ThetaFacCompl.q_zero_left (hsmul : ∀ a ∈ Z, ∀ c ∈ Z, ∀ t : ℂ, q (t • a) c = t * q a c) {c : M} (hc : c ∈ Z) :
    q 0 c = 0 := by sorry
