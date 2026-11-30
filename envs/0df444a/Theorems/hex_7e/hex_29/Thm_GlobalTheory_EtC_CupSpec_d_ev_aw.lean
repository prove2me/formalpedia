-- Prove2me | Theorems.hex_7e.hex_29.Thm_GlobalTheory_EtC_CupSpec_d_ev_aw
-- name    : GlobalTheory.EtC.CupSpec.d_ev_aw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:12.286275+00:00
-- url     : https://prove2.me/theorems/7e2992e0-5e42-5f30-902b-2ffdeab0ea42
-- title:
--   Cup Spec: d ev aw
-- statement:
--   The Cup Spec construction uses the d ev aw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L207-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean#L207-L238

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}

theorem GlobalTheory.EtC.CupSpec.d_ev_aw {k n₁ m₁ k₁ : ℤ} {hk : n + m = k} (hn : n + 1 = n₁) (hm : m + 1 = m₁) (hk₁ : k + 1 = k₁)
    {a : Cochain ((chains R).obj E) I n} {b : Cochain ((chains R).obj E) J m} {c : Cochain ((chains R).obj E) K k}
    {c₁ c₂ : Cochain ((chains R).obj E) K k₁} {e₁ : n₁ + m = k₁} {e₂ : n + m₁ = k₁} (hc : μ.IsAW hk a b c)
    (h₁ : μ.IsAW e₁ (δ n n₁ a) b c₁) (h₂ : μ.IsAW e₂ a (δ m m₁ b) c₂) (N : ℕ) (w w' : ℤ) (h : -(N : ℤ) + k = w)
    (h' : -(N : ℤ) + k₁ = w') (x : Sx E N U) :
    Sec.map (K.d w w') (ev c N w h U x) + sg k₁ • rem μ a b w' x = ev c₁ N w' h' U x + sg n • ev c₂ N w' h' U x := by sorry
