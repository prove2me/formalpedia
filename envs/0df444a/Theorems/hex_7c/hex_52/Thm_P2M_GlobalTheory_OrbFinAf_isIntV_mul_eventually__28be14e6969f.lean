-- Prove2me | Theorems.hex_7c.hex_52.Thm_P2M_GlobalTheory_OrbFinAf_isIntV_mul_eventually__28be14e6969f
-- name    : P2M_GlobalTheory_OrbFinAf_isIntV_mul_eventually__28be14e6969f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:52.61117+00:00
-- url     : https://prove2.me/theorems/7c528414-e17c-504d-be7a-01dfe0194b27
-- title:
--   P2 M Global Theory Orb Fin Af is Int V mul eventually  28be14e6969f: P2 M Global Theory Orb Fin Af is Int V mul eventually  28be14e6969f
-- statement:
--   The P2 M Global Theory Orb Fin Af is Int V mul eventually  28be14e6969f construction uses the P2 M Global Theory Orb Fin Af is Int V mul eventually  28be14e6969f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIsIntegralInCompletedTensorBasisMulExp.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIsIntegralInCompletedTensorBasisMulExp.lean#L46-L49

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_OrbFinAf_isIntV_mul_eventually__28be14e6969f : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p),
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∀ a b : Qv v ⊗[ℚ] G.C,
      IsIntV G v a → IsIntV G v b → IsIntV G v (a * b) := by sorry

alias «GlobalTheory».«OrbFinAf».«isIntV_mul_eventually'» := P2M_GlobalTheory_OrbFinAf_isIntV_mul_eventually__28be14e6969f
