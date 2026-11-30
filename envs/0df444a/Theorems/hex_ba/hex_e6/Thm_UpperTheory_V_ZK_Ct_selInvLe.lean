-- Prove2me | Theorems.hex_ba.hex_e6.Thm_UpperTheory_V_ZK_Ct_selInvLe
-- name    : UpperTheory.V.ZK.Ct.selInvLe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:20:46.969136+00:00
-- url     : https://prove2.me/theorems/bae65c9a-ce7d-55e1-8ec6-08b4307e7811
-- title:
--   Ct: sel Inv Le
-- statement:
--   The Ct construction uses the sel Inv Le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/SelmerOrderCounts/SelInvLe.lean#L161-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/SelmerOrderCounts/SelInvLe.lean#L161-L227

import Definitions.hex_96.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_ActU
import Definitions.hex_a0.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_PowEqOneOfDvd
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_TwoLe
import Definitions.hex_78.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_SelInvLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.ZK UpperTheory.V.ZK.Ct

theorem UpperTheory.V.ZK.Ct.selInvLe :
    ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (l c ν a : ℕ) (ζ : (𝓞 F)ˣ) (γ : F ≃ₐ[L] F) (D : Dat (Additive Fˣ) (HeightOneSpectrum (𝓞 F) →₀ ℤ)), l.Prime → Lay l c ν ζ γ → IsDat γ a D → Finite (SelL l L) → Finite (D.SelInv l) ∧ Nat.card (D.SelInv l) ≤ Nat.card (SelL l L) * l ^ 2 := by sorry
