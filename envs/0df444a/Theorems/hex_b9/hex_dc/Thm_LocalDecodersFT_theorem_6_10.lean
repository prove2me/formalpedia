-- Prove2me | Theorems.hex_b9.hex_dc.Thm_LocalDecodersFT_theorem_6_10
-- name    : LocalDecodersFT.theorem_6_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:42.95743+00:00
-- url     : https://prove2.me/theorems/b9dc11f1-aeb8-5315-89c6-7f1e4f9ad73d
-- title:
--   Theorem 6.10 — bounded injection error rate $\mathbb P[\mathcal B_{\mathrm{inj}}^c\cap\mathrm{Wrong}_{\mathrm{inj}}]\le c_bp$
-- statement:
--   Work in the setting of Theorem 6.9, with constants for which all its conclusions hold. Let $\mathrm{Wrong}_{\mathrm{inj}}$ be the event that the accepted injected state at time $T_{\mathrm{inj}}$ differs from the ideal encoded state by a non-trivial logical Pauli error. Then there exist constants $p'_*$ with $0<p'_*\le p^*/2$ and $c_b>0$ such that for all $0<p\le p'_*$
--   $$\mathbb P[\mathcal B_{\mathrm{inj}}^c\cap\mathrm{Wrong}_{\mathrm{inj}}]\le c_b\,p.$$
--
--   The logical error added during injection is therefore $O(p)$, which can be made smaller than the distillation threshold.
--
--   Differences from the source:
--   - reading: Wrong_inj: the accepted injected state differs from the ideal encoded state by a non-trivial logical Pauli error → in the diagnostic read out at T_inj, the injection residual R_inj has odd overlap with the support of Z̄ = Z_{q⋆} Z_{γ_Z}; reason: the paper defines no state-level event for the classical diagnostic; its proof (p. 74-75) identifies the logical action of the residual R_C as crossing Z̄ an odd number of times
--   - encoding: for all p ≤ p'_* → for all 0 < p ≤ p'_*; reason: the standing assumption 0 < p of Definition 2.1
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 6.10, p. 74

import Mathlib
import Definitions.hex_be.hex_08.Def_LocalDecodersFT_Wall

namespace LocalDecodersFT

/-- Theorem 6.10 (bounded injection error rate; arXiv:2609.11457v2, p. 74). In the setting of
Theorem 6.9, with constants for which its conclusions hold, let `Wrong_inj` be the event that the
accepted injected state at time `T_inj` differs from the ideal encoded state by a non-trivial
logical Pauli error (reading: the injection residual `R_inj` of the diagnostic read out at
`T_inj` flips the logical `Z̄`). Then there exist constants `p'_*` with `0 < p'_* ≤ p*/2` and
`c_b > 0` such that for all `0 < p ≤ p'_*`, `P[ℬ_inj^c ∩ Wrong_inj] ≤ c_b p`. -/
theorem theorem_6_10 :
    ∃ (pstar c cr C' α : ℝ) (t0 : ℕ) (β γ : ℝ) (n q qs qd : ℕ) (M cinj : ℝ),
      0 < pstar ∧ 0 < c ∧ 0 < cr ∧ 0 < C' ∧ 0 < α ∧ 0 < t0 ∧ SparsityParams β γ n ∧
      0 < q ∧ 0 < qs ∧ 0 < qd ∧ 1 ≤ M ∧ 0 < cinj ∧
      LifetimeBound pstar c cr C' α t0 β n q qs ∧
      InjectionBound pstar cr C' α t0 β γ n q qs qd M cinj ∧
      ∃ p'star cb : ℝ, 0 < p'star ∧ p'star ≤ pstar / 2 ∧ 0 < cb ∧
        ∀ (L : ℕ) [NeZero L] (p : ℝ), 0 < p → p ≤ p'star →
          ∀ μ : MeasureTheory.Measure ((surfFamily L q qs t0 n).Loc → Bool), IsPBounded μ p →
            ∀ K : ℕ, (K : ℕ∞) = (surfFamily L q qs t0 n).cutoff cr L β n →
              μ {ω | ¬ (injDiag L q qs t0 n cr M K qd).Bad ((surfFamily L q qs t0 n).cutoff cr L β n)
                  β γ n ω (wallTime M t0 n K) ∧ WrongInj L q qs t0 n cr M K qd β γ ω} ≤
                ENNReal.ofReal (cb * p) := by sorry

end LocalDecodersFT
