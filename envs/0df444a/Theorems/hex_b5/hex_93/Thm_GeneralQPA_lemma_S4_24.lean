-- Prove2me | Theorems.hex_b5.hex_93.Thm_GeneralQPA_lemma_S4_24
-- name    : GeneralQPA.lemma_S4_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:07.268344+00:00
-- url     : https://prove2.me/theorems/b5939e33-a7e6-54eb-8811-83a289b7f388
-- title:
--   Lemma S4.24 — ordering of the target F-symbol under one-box moves of the environment
-- statement:
--   Let $[\lambda]$ be a valid environment for the input $[\varsigma]$ with $m\ge1$ outputs and fix a target $k$. Compare $F=F\big[[\lambda]\,[m-1]\,[1];[\varsigma-e_k]\,[m];[\varsigma]\big]$ with the F-symbol $F'$ of $[\lambda']=[\lambda-e_s+e_t]$, $s\ne t$, where $\lambda_s>\varsigma_{s+1}$ (if $s\le d-1$) and $\lambda_t<\varsigma_t$. The six cases $s\ge k>t$, $k\le s<t$, $s<t<k$, $s<k\le t$, $k>s>t$, $s>t\ge k$ are exhaustive;
--
--   $$F'\ge F\ \text{ if } s\ge k>t,\ k\le s<t\ \text{or}\ s<t<k;\qquad F'\le F\ \text{ if } s<k\le t,\ k>s>t\ \text{or}\ s>t\ge k,$$
--
--   and the inequalities are strict except when $F=F'=0$. These monotonicity rules drive the domination argument of Lemma S4.25.
--
--   Differences from the source:
--   - encoding: 'strict, apart from the case F = F′ = 0' → F < F′ ∨ (F = 0 ∧ F′ = 0) (resp. F′ < F ∨ …); reason: the same statement
--   - encoding: F-symbol F[[λ][m−1][1]; [ς−e_i][m]; [ς]] → fSymbol: the square root of Eq. (S19)'s radicand when [ς − e_i] is valid, 0 otherwise; reason: Eq. (S19)
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.24, p. 34 (PDF 50)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.24 (Ordering of F-symbols), PDF 50. Let `[λ]` be a valid environment of `[ς]`
(`m ≥ 1` outputs), `k` the target, and `[λ′] = [λ − e_s + e_t]` (`s ≠ t`) with `λ_s > ς_{s+1}`
(`s ≤ d − 1`) and `λ_t < ς_t` (Eq. (S211)). With `F`, `F′` the F-symbols for `[ς − e_k]`: the six
cases (S212) are exhaustive; `F′ ≥ F` if `s ≥ k > t`, `k ≤ s < t` or `s < t < k`; `F′ ≤ F` if
`s < k ≤ t`, `k > s > t` or `s > t ≥ k` (Eq. (S213)); the inequalities are strict unless
`F = F′ = 0` (Eq. (S214)). -/
theorem lemma_S4_24 {d : ℕ} (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m)
    (hlam : IsValidEnv ς lam m) (k s t : Fin d) (hst : s ≠ t)
    (hs : ∀ h : s.val + 1 < d, ς (nextRow s h) < lam s) (ht : lam t < ς t) :
    let F := fSymbol ς lam m k
    let F' := fSymbol ς (lam - unitVec s + unitVec t) m k
    ((k ≤ s ∧ t < k) ∨ (k ≤ s ∧ s < t) ∨ (s < t ∧ t < k) ∨ (s < k ∧ k ≤ t) ∨
        (s < k ∧ t < s) ∨ (t < s ∧ k ≤ t)) ∧
    ((k ≤ s ∧ t < k) ∨ (k ≤ s ∧ s < t) ∨ (s < t ∧ t < k) →
        F ≤ F' ∧ (F < F' ∨ (F = 0 ∧ F' = 0))) ∧
    ((s < k ∧ k ≤ t) ∨ (s < k ∧ t < s) ∨ (t < s ∧ k ≤ t) →
        F' ≤ F ∧ (F' < F ∨ (F = 0 ∧ F' = 0))) := by sorry

end GeneralQPA
