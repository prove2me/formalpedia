-- Prove2me | Theorems.hex_7c.hex_3f.Thm_GlobalTheory_DiscEval_exists_isEval_rate
-- name    : GlobalTheory.DiscEval.exists_isEval_rate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:53:34.103652+00:00
-- url     : https://prove2.me/theorems/7c3fedfb-fb17-5e07-bd1a-25d32cad7427
-- title:
--   Disc Eval: exists is Eval rate
-- statement:
--   The Disc Eval construction uses the exists is Eval rate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L123-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L123-L145

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}

theorem GlobalTheory.DiscEval.exists_isEval_rate [IsPrecomplete (Ideal.span {(p : C)}) C] (hp : IsUnit (p : B))
    (h : ∀ c, i (o c) = κ (a c)) {L : PowerSeries K} (hL : OnDisc p a L) {x : C}
    (hx : ∃ M : ℕ, (p : C) ∣ x ^ M) : ∃ y : B, IsEval p i κ L (i x) y ∧ ∃ D N : ℕ, 0 < N ∧
      (∀ k, ∃ w : C, (p : B) ^ D * (κ (coeff k L) * i x ^ k) = i ((p : C) ^ (k / N) * w)) ∧
      ∀ n, ∃ w : C, (p : B) ^ D * (psum κ L (i x) n - y) = i ((p : C) ^ (n / N) * w) := by sorry
