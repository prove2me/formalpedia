-- Prove2me | Theorems.hex_c7.hex_69.Thm_GlobalTheory_IoInj_abstract
-- name    : GlobalTheory.IoInj.abstract
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:58:56.765448+00:00
-- url     : https://prove2.me/theorems/c769dfb1-7803-52a2-9b0a-38dfc1442b87
-- title:
--   Io Inj: abstract
-- statement:
--   The Io Inj construction uses the abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L93-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L93-L293

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IoInj
open PowerSeries
variable {A E B W ι : Type} [CommRing A] [CommRing E] [CommRing B] [CommRing W] [Fintype ι]

theorem GlobalTheory.IoInj.abstract (j : A →+* E) (f : E →+* W) (g : A →+* B) (c : B →+* W) (hcomm : ∀ a, f (j a) = c (g a))
    (p : ℕ) (t π U : A) (n : ℕ) (hU : IsUnit U) (hp : (p : A) = U * t ^ (n + 1))
    (e : ι → A) (hee : ∀ i, e i * e i = e i) (hsum : ∑ i, e i = 1)
    (dich : ∀ a i, (∃ b, e i * a = t * b) ∨ ∃ (b : A) (k : ℕ) (u : A), IsUnit u ∧
      e i * a = t * b + π ^ k * u * e i)
    (hA : ∀ a : ℕ → A, (∀ k k', k ≤ k' → (p : A) ^ k ∣ a k - a k') → ∃ L, ∀ k, (p : A) ^ k ∣ a k - L)
    (hπ : IsUnit (j π)) (hE : IsAdicComplete (Ideal.span {(p : E)}) E)
    (hdense : ∀ x : E, ∃ (a : A) (m : ℕ), x * j (π ^ m) - j a ∈ Ideal.span {(p : E) ^ 1})
    (hsat : ∀ (a : A) (k : ℕ), j a ∈ Ideal.span {(p : E) ^ k} → ∃ b, a = (p : A) ^ k * b)
    (hWJ : (p : W) ∈ Ideal.jacobson (⊥ : Ideal W)) (hWtf : ∀ x : W, (p : W) * x = 0 → x = 0)
    (hcs : ∀ (y : B) (x : W), c y = (p : W) * x → ∃ y', c y' = x)
    (hBJ : g π ∈ Ideal.jacobson (⊥ : Ideal B)) (hne : ∀ i, f (j (e i)) ≠ 0) :
    Function.Injective f ∧ (∀ x, IsUnit (f x) → IsUnit x) ∧
      (∀ (x : E) (y : W), f x = (p : W) * y → ∃ x', x = (p : E) * x') ∧
      ∀ x : E, (∃ y, c y = f x) → ∃ a, j a = x := by sorry
