-- Prove2me | Theorems.hex_d2.hex_0b.Thm_UpperTheory_V_ZK_Ct_selInj
-- name    : UpperTheory.V.ZK.Ct.selInj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:00:42.079133+00:00
-- url     : https://prove2.me/theorems/d20be495-4d30-508f-844e-29a9590cf741
-- title:
--   Ct: sel Inj
-- statement:
--   The Ct construction uses the sel Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/SelmerOrderCounts/SelInj.lean#L44-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/SelmerOrderCounts/SelInj.lean#L44-L114

import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_TwoLe
import Definitions.hex_34.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_SelInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.ZK UpperTheory.V.ZK.Ct

theorem UpperTheory.V.ZK.Ct.selInj :
    ∀ (Y I : Type) [AddCommGroup Y] [AddCommGroup I] (D : Dat Y I), ∀ l : ℕ, (l : ℤ) ∣ (D.a : ℤ) - 1 → 0 < l → Finite (D.SelInv l) → Nat.card {w : D.W // (l : ℤ) • w = 0} ≤ Nat.card (D.SelInv l) := by sorry
