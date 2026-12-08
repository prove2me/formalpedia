-- Prove2me | Theorems.hex_65.hex_c9.Thm_SharpQCap_theorem_1
-- name    : SharpQCap.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:58.429664+00:00
-- url     : https://prove2.me/theorems/65c91d68-0512-5f47-b186-da65fd9e279d
-- title:
--   Theorem 1 — exponential strong converse for antidegradable channels: $F_n\le2^{-\gamma_rn}$ whenever $M_n\ge2^{nr}$, and $Q_{\exp}^{(\dagger)}(\mathcal N)=0$
-- statement:
--   Let $\mathcal N:A'\to B$ be a finite-dimensional antidegradable channel. For every $r>0$ there are $\gamma_r>0$ and $n_r$ such that for every $n\ge n_r$, every $M\ge2^{nr}$ and every generalized $(n,M)$ Bell-target scheme for $\mathcal N$ (arbitrary state on $RA'^n$, arbitrary collective decoder),
--   $$F_n\le2^{-\gamma_rn}.$$
--   In particular $Q_{\exp}^{(\dagger)}(\mathcal N)=0$.
--
--   Differences from the source:
--   - encoding: a finite-dimensional input system A′ → A′ a nonempty finite type; reason: a 0-dimensional system has no state; excludes only that undefined case
--   - encoding: capacities, lim inf and lim sup as extended real numbers → EReal sSup/sInf, lim inf/lim sup of the coerced real sequences; reason: Lean convention; same values, no junk value of a real sup/inf
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Theorem 1, p. 4

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Theorem 1, p. 4:
"Let `N : A′ → B` be antidegradable and finite-dimensional. For every `r > 0` there are constants
`γ_r > 0` and `n_r` such that every generalized `(n, M_n)` Bell-target scheme with `M_n ≥ 2^{nr}`
obeys `F_n ≤ 2^{−γ_r n}`, `n ≥ n_r` (17). In particular `Q_exp(†)(N) = 0`, for arbitrary encoders
and arbitrary collective decoders."

`γ_r` and `n_r` depend only on `N` and `r`. The input system is nontrivial (`Nonempty A'`).
-/

namespace SharpQCap

open WildeQIT

/-- **Theorem 1** (exponential strong converse for antidegradable channels). -/
theorem theorem_1 {A' B : Type} [Fintype A'] [DecidableEq A'] [Nonempty A'] [Fintype B]
    [DecidableEq B] (N : QChannel A' B) (hN : IsAntidegradable N) :
    (∀ r : ℝ, 0 < r → ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ M : ℕ,
      (2 : ℝ) ^ ((n : ℝ) * r) ≤ M → ∀ S : BellScheme N n M,
        S.fidelity ≤ (2 : ℝ) ^ (-(γ * n))) ∧
    Qexp N = 0 := by sorry

end SharpQCap
