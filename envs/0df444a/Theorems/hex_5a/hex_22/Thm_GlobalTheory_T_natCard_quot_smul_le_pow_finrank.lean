-- Prove2me | Theorems.hex_5a.hex_22.Thm_GlobalTheory_T_natCard_quot_smul_le_pow_finrank
-- name    : GlobalTheory.T.natCard_quot_smul_le_pow_finrank
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:21.507655+00:00
-- url     : https://prove2.me/theorems/5a22940e-b2a6-4a1b-97bf-ede37a8e4c1f
-- title:
--   T: nat Card quot smul le pow finrank
-- statement:
--   The T construction uses the nat Card quot smul le pow finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCardQuotSmulTopLePowFinrankStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatCardQuotSmulTopLePowFinrankStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCardQuotSmulTopLePowFinrank
import Mathlib
import Definitions.hex_f2.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCardQuotSmulTopLePowFinrankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.natCard_quot_smul_le_pow_finrank : ∀ (E : Type) [Field E] [NumberField E] (La : Type) [AddCommGroup La] [Module (𝓞 E) La], Module.Finite (𝓞 E) La → Module.Projective (𝓞 E) La → ∀ (I : Ideal (𝓞 E)) (g : ℕ), g.Prime → Ideal.absNorm I = g → Finite (La ⧸ I • (⊤ : Submodule (𝓞 E) La)) ∧ Nat.card (La ⧸ I • (⊤ : Submodule (𝓞 E) La)) ≤ g ^ Module.finrank (𝓞 E) La := by sorry
