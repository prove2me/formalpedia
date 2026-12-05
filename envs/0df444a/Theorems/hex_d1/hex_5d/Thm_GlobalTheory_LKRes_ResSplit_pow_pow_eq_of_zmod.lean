-- Prove2me | Theorems.hex_d1.hex_5d.Thm_GlobalTheory_LKRes_ResSplit_pow_pow_eq_of_zmod
-- name    : GlobalTheory.LKRes.ResSplit.pow_pow_eq_of_zmod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:47:04.268144+00:00
-- url     : https://prove2.me/theorems/d15d9a34-0774-5938-83c6-f9389c335765
-- title:
--   Res Split: pow pow eq of zmod
-- statement:
--   The Res Split construction uses the pow pow eq of zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSumFrobeniusGcd.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSumFrobeniusGcd.lean#L7-L20

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_93.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSumFrobeniusGcd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit

theorem GlobalTheory.LKRes.ResSplit.pow_pow_eq_of_zmod {p : ℕ} {F : Type} [CommMonoid F] {r : ℕ} {ζ : F} (hζ : ζ ^ (p ^ r - 1) = 1)
    (hp : 0 < p) {m₁ m₂ : ℕ} (h : (m₁ : ZMod r) = m₂) : ζ ^ p ^ m₁ = ζ ^ p ^ m₂ := by sorry
