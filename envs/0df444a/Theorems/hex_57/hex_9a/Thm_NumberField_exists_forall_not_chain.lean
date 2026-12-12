-- Prove2me | Theorems.hex_57.hex_9a.Thm_NumberField_exists_forall_not_chain
-- name    : NumberField.exists_forall_not_chain
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-12T07:00:37.376585+00:00
-- url     : https://prove2.me/theorems/579abe9c-17d5-5f70-82b5-d8487b14b89c
-- title:
--   No long chains of high-height approximation hyperplanes
-- statement:
--   Let $K$ be a number field with an ordered coordinate set of size $n+1$, where $n\ge1$. At every infinite place and at each place in a fixed finite set $S$ of finite places, fix $n+1$ independent $K$-linear forms $L_{v,i}$ and real exponents $c_{v,i}$. For $Q>1$, let $V(Q)$ be the $K$-span of the vectors integral outside $S$ satisfying $|L_{v,i}(x)|_v\le Q^{c_{v,i}}$ at all the specified places. Suppose the sum of the exponents, counted with multiplicity at infinite places and once at finite places, is at most $-\varepsilon/2$ for some $\varepsilon>0$. Let $t$ be the number of specified places, counted once each.
--
--   For every real $C_5$, there exist $m\ge0$, $\sigma>0$, and a real threshold $Q_{\mathrm{low}}$ such that no sequence $Q_0,\ldots,Q_m$ satisfies all of the following. Each $Q_h>1$ has $\log Q_h\ge Q_{\mathrm{low}}$. Each consecutive pair has $\log Q_{h+1}\ge 2\sigma^{-1}\log Q_h$. For every $h$, the span $V(Q_h)$ has dimension $n$ and logarithmic height at least $\varepsilon\log Q_h/(4t)-C_5$.
-- source:
--   Ralf Stephan, Subspace Theorems, NumberField.exists_forall_not_chain, https://github.com/rwst/Subspace-Theorems/blob/c98e05fbc89b07c4fca5f45e9a1d0bf7ac97c0ba/DiophantineApproximation/PenultimateMinimum.lean (Apache 2.0). Adapted to Lean 4.33.1 with the imported height definitions. Part of the proof of the integer-vector subspace theorem https://prove2.me/theorems/fce873f8-d594-4fb4-8f8a-e6c58c6ee72d.

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data

set_option autoImplicit false

section

open Finset Module

noncomputable section

namespace NumberField

open MvPolynomial Height exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] [Nonempty ι]

omit [DecidableEq ι]

theorem exists_forall_not_chain {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) (C₅ : ℝ) :
    ∃ (m : ℕ) (σ Qlow : ℝ), 0 < σ ∧
      ∀ Q : Fin (m + 1) → ℝ, (∀ h, 1 < Q h) → (∀ h, Qlow ≤ Real.log (Q h)) →
        (∀ h : Fin m, 2 * σ⁻¹ * Real.log (Q h.castSucc) ≤ Real.log (Q h.succ)) →
        (∀ h, Module.finrank K (approxSpan Sfin L cf (Q h)) = n) →
        (∀ h, ε * Real.log (Q h)
              / (4 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ)) - C₅
            ≤ (approxSpan Sfin L cf (Q h)).logHeight) → False := by sorry

end NumberField

end

end
