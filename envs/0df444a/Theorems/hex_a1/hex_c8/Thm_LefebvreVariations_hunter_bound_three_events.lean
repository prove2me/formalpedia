-- Prove2me | Theorems.hex_a1.hex_c8.Thm_LefebvreVariations_hunter_bound_three_events
-- name    : LefebvreVariations.hunter_bound_three_events
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-12T01:01:08.554812+00:00
-- url     : https://prove2.me/theorems/a1c8ec81-fd7e-561d-88d0-3ac23e1f29a6
-- title:
--   Lefebvre's variations — Hunter's union bound for three events with a choice of parents
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $B_0, B_1, B_2$ be events in a probability space, and choose for each $j=1,2$ a *parent* $\mathrm{parent}(j) < j$ (so $\mathrm{parent}(1)=0$ and $\mathrm{parent}(2)\in\{0,1\}$). Then
--
--   $$\Pr(B_0 \cup B_1 \cup B_2) = \Pr(B_0) + \sum_{j=1}^{2} \Pr\bigl(B_0^c \cap \cdots \cap B_{j-1}^c \cap B_j\bigr)$$
--
--   $$\le \Pr(B_0) + \sum_{j=1}^{2} \Pr\bigl(B_{\mathrm{parent}(j)}^c \cap B_j\bigr) = \sum_j \Pr(B_j) - \sum_{j=1}^{2} \Pr\bigl(B_{\mathrm{parent}(j)} \cap B_j\bigr).$$
--
--   The first equality is the disjoint decomposition of a union by first occurrence; the inequality drops earlier exclusions in favour of the single parent; the last identity rewrites each parent term by splitting $B_j$ along $B_{\mathrm{parent}(j)}$.
--
--   **Why this is a Lefebvre variation.** This is the case $r=3$ of Hunter's bound (eq. (3.16) in Kall-Mayer): the smallest case in which the choice of parents is genuinely free, since $\mathrm{parent}(2)$ may be $0$ or $1$.
--
--   **Formalization Note.** Probabilities are `μ.real` for a probability measure `μ`; events are indexed by `Fin 3` and the sums run over the filtered index set $\{j : \mathrm{Fin}\ 3 \mid 0 < j\}$.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). D. Hunter, An upper bound for the probability of a union, J. Appl. Probability 13 (1976), 597-603; the statement is the parent's (eq. (3.16) of Kall-Mayer, Stochastic Linear Programming, 2005) for r = 3.

import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace LefebvreVariations

/-- The case `r = 3` events of `KallMayerSLP.Bonferroni.eq_3_16_hunter_bound` (Hunter's bound): for events
`B₀, B₁, B₂` and any choice of "parents" `parent j < j` for `j = 1, 2` (so `parent 1 = 0` and `parent 2 ∈ {0, 1}`),
`P(B₀ ∪ B₁ ∪ B₂) = P(B₀) + Σ_{j=1,2} P(B₀ᶜ ∩ ⋯ ∩ B_{j−1}ᶜ ∩ B_j) ≤ P(B₀) + Σ_{j=1,2} P(B_{parent j}ᶜ ∩ B_j)
= Σ_j P(B_j) − Σ_{j=1,2} P(B_{parent j} ∩ B_j)`.
Source: D. Hunter, *An upper bound for the probability of a union*, J. Appl. Probability 13 (1976), 597–603 (cited from
memory); the statement is the parent's (eq. (3.16) of Kall–Mayer, *Stochastic Linear Programming*, 2005) for `r = 3`. -/
theorem hunter_bound_three_events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Fin 3 → Set Ω) (hB : ∀ i, MeasurableSet (B i))
    (parent : Fin 3 → Fin 3) (hparent : ∀ j : Fin 3, 0 < (j : ℕ) → parent j < j) :
    μ.real (⋃ i, B i) =
        μ.real (B ⟨0, by norm_num⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)),
            μ.real ((⋂ i, ⋂ (_ : i < j), (B i)ᶜ) ∩ B j) ∧
      μ.real (B ⟨0, by norm_num⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)),
            μ.real ((⋂ i, ⋂ (_ : i < j), (B i)ᶜ) ∩ B j) ≤
        μ.real (B ⟨0, by norm_num⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)),
            μ.real ((B (parent j))ᶜ ∩ B j) ∧
      μ.real (B ⟨0, by norm_num⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)),
            μ.real ((B (parent j))ᶜ ∩ B j) =
        ∑ j, μ.real (B j) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < (j : ℕ)),
            μ.real (B (parent j) ∩ B j) := by sorry

end LefebvreVariations
