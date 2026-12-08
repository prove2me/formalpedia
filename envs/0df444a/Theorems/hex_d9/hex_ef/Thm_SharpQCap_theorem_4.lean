-- Prove2me | Theorems.hex_d9.hex_ef.Thm_SharpQCap_theorem_4
-- name    : SharpQCap.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:18.739234+00:00
-- url     : https://prove2.me/theorems/d9ef4218-873c-5c28-a4cd-48d11a0948f5
-- title:
--   Theorem 4 — exponential strong converse for degradable channels: $F_n\le2^{-\gamma_\Delta n}$ above $Q(\mathcal N)+\Delta$, and $Q_{\exp}^{(\dagger)}=Q^\dagger=Q=Q^{(1)}$
-- statement:
--   Let $\mathcal N:A'\to B$ be a finite-dimensional degradable channel. For every $\Delta>0$ there are $\gamma_\Delta>0$ and $n_0$ such that for every $n\ge n_0$ and every generalized $(n,M_n)$ Bell-target scheme with rate $r_n=\frac1n\log M_n\ge Q(\mathcal N)+\Delta$,
--   $$F_n\le2^{-\gamma_\Delta n}.$$
--   Consequently $Q_{\exp}^{(\dagger)}(\mathcal N)=Q^\dagger(\mathcal N)=Q(\mathcal N)=Q^{(1)}(\mathcal N)$.
--
--   Differences from the source:
--   - reading: every scheme with r_n ≥ Q(N) + ∆ obeys F_n ≤ 2^{−γ_∆ n} for all sufficiently large n → one threshold n₀ for all schemes: ∀ n ≥ n₀, every scheme with r_n ≥ Q(N) + ∆ has F_n ≤ 2^{−γ n}; reason: this is what the proof delivers ('for all sufficiently large n, every scheme at rate at least Q^(1)(N) + ∆ satisfies F_n < 2^{−cn}', p. 6), and it implies the per-sequence reading
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Theorem 4, p. 6

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Definitions.hex_59.hex_7f.Def_SharpQCap_CoherentInfo

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Theorem 4, p. 6:
"Let `N` be a finite-dimensional degradable channel. For every `∆ > 0` there is a `γ_∆ > 0` such
that every generalized `(n, M_n)` Bell-target scheme with `r_n ≥ Q(N) + ∆` obeys `F_n ≤ 2^{−γ_∆ n}`
for all sufficiently large `n`. Consequently `Q_exp(†)(N) = Q†(N) = Q(N) = Q^(1)(N)` (30)."

Reading: "for all sufficiently large `n`" is uniform over schemes (one `n₀` for all schemes), as
the proof delivers ("for all sufficiently large `n`, every scheme at rate at least
`Q^(1)(N) + ∆` satisfies `F_n < 2^{−cn}`"); this implies the per-sequence reading.
-/

namespace SharpQCap

open WildeQIT

/-- **Theorem 4** (exponential strong converse for degradable channels at the capacity). -/
theorem theorem_4 {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    (N : QChannel A' B) (hN : IsDegradable N) :
    (∀ Δ : ℝ, 0 < Δ → ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ M : ℕ,
      Qcap N + (Δ : EReal) ≤ ((Real.logb 2 M / n : ℝ) : EReal) → ∀ S : BellScheme N n M,
        S.fidelity ≤ (2 : ℝ) ^ (-(γ * n))) ∧
    Qexp N = Qdag N ∧ Qdag N = Qcap N ∧ Qcap N = Q1 N := by sorry

end SharpQCap
