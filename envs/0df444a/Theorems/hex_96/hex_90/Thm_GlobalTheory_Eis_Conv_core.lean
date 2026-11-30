-- Prove2me | Theorems.hex_96.hex_90.Thm_GlobalTheory_Eis_Conv_core
-- name    : GlobalTheory.Eis.Conv.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:13:55.896295+00:00
-- url     : https://prove2.me/theorems/96909e7c-e3de-50ee-846f-aafbe6ebe642
-- title:
--   Conv: core
-- statement:
--   The Conv construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L250-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L250-L372

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {E A : Type} [Field E] [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
variable [Nontrivial A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [Invertible (2 : A)]

theorem GlobalTheory.Eis.Conv.core (j : E →+* A) (e : n ⊕ n ≃ ι) {σ : A →+* A} (hσc : Continuous σ) (hσ : ∀ x, σ (σ x) = x)
    (hσj : ∀ x ∈ j.range, σ x ∈ j.range) {s : Aˣ} (hs : σ s.1 = s.1) {ν : Aˣ →* ℝ≥0} (hν : Continuous ν)
    (hνσ : ∀ x, ν (Units.map σ.toMonoidHom x) = ν x) (hνj : ∀ x : Aˣ, x.1 ∈ j.range → ν x = 1) {b : ℝ} (hb : 0 < b)
    (hνs : (ν s : ℝ) = b⁻¹)
    (hD : ∀ Ω : Set A, IsCompact Ω → {x : E | j x ∈ Ω}.Finite ∧
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ ω ∈ Ω, ∀ x : E, j x = s.1 ^ m * ω → x = 0)
    (hR : ∃ Ω : Set A, IsCompact Ω ∧ ∀ β : GL n A, ∃ (δ : GL n E) (l : n → ℤ) (c : GL n A),
      (∀ i k, c.1 i k ∈ Ω ∧ c⁻¹.1 i k ∈ Ω) ∧ δ.1.map j * β.1 = diagonal (fun i => (s ^ l i).1) * c.1)
    (hC : ∃ (Ω : Set A) (C : ℝ), IsCompact Ω ∧ ∀ m : n → ℕ, ∃ Y : Finset (Matrix n n A),
      (Y.card : ℝ) ≤ C * ∏ i, b ^ (Fintype.card n * m i) ∧ ∀ S : Matrix n n A, cT σ S = -S → ∃ S₀ : Matrix n n E, ∃ y ∈ Y,
        ∃ ω : Matrix n n A, (∀ i k, ω i k ∈ Ω) ∧
          S = S₀.map j + y + diagonal (fun i => s.1 ^ m i) * ω * diagonal (fun i => s.1 ^ m i))
    {U : GL n A} (hU : cT σ U.1 = U.1) (hUj : U ∈ (bc j).range) {Q : Type} {p k : Q → GL ι A}
    (hp : ∀ q, p q ∈ UJ σ (dblGram e U.1)) (hp' : ∀ q, KeepsDiag e (p q).1) (hk : Bdd k)
    (hγ : ∀ q, p q * k q ∈ (bc j).range)
    (hi : ∀ q q', p q' * k q' * (p q * k q)⁻¹ ∈ stabGL (diagSub A e) → q = q') :
    ∃ (C : ℝ) (m : Q → n → ℕ), (∀ q (x : Aˣ), x.1 = (leviMat e (p q).1).det → (ν x : ℝ) ≤ C * ∏ i, (b ^ m q i)⁻¹) ∧
      ∀ (μ : n → ℕ) (T : Finset Q), (∀ q ∈ T, m q = μ) → (T.card : ℝ) ≤ C * ∏ i, b ^ (Fintype.card n * μ i) := by sorry
