-- Prove2me | Theorems.hex_75.hex_ec.Thm_AdessoEoF_eq_S62
-- name    : AdessoEoF.eq_S62
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:44.892238+00:00
-- url     : https://prove2.me/theorems/75ec9f33-4324-527f-a819-4903ea8d243d
-- title:
--   Eq. (S62) — the affine bound for single modes of a larger bipartite system
-- statement:
--   Let $|\psi\rangle$ be a normalized finite-energy pure state of a bipartite bosonic system, let $a$ be one of Alice's modes and $b$ one of Bob's modes, let $\rho_{ab}$ be the two-mode marginal on these modes and $\hat D_t=(ta-b^\dagger)^\dagger(ta-b^\dagger)$. For $0<q<t\le1$,
--
--   $$
--   E(\psi)\;\ge\;E_F(\rho_{ab})\;\ge\;\mathcal E(q)-\lambda_{q,t}\big[\langle\hat D_t\rangle_\psi-d_t(q)\big].
--   $$
--
--   The affine bound thus extends to any pair of single modes inside larger local systems.
--
--   Differences from the source:
--   - encoding: the real inequality $E(\psi)+\lambda_{q,t}[\langle\hat D_t\rangle_\psi-d_t(q)]\ge\mathcal E(q)$ → the equivalent inequality $E(\psi)+\lambda_{q,t}\langle\hat D_t\rangle_\psi\ge\mathcal E(q)+\lambda_{q,t}d_t(q)$ in $[0,\infty]$; reason: all terms are nonnegative; moving the term $-\lambda d_t(q)$ across changes no instance and keeps a possibly infinite entropy meaningful
--   - encoding: states and operators on the Fock space → coefficient functions and Fock-basis matrices; one mode has index type `Unit → ℕ` ($\cong\mathbb N$); reason: a separable Hilbert space with its Fock basis; same instances
--   - reading: $E_F$ as the infimum over pure-state decompositions $\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|$ (Eq. (1)); Sec. S2 also mentions decompositions by probability measures → infimum over countable decompositions (indexed by $\mathbb N$, components arbitrary unit vectors), valued in $[0,\infty]$; reason: Eq. (1) is the definition the paper states; finite ensembles are padded with zero weights
--   - encoding: a larger bipartite bosonic system → Alice's modes and Bob's modes indexed by arbitrary finite types; reason: every finite set of modes is such a type
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 10, Eq. (S62)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock

open scoped ENNReal

namespace AdessoEoF

/-- **Affine bound inside a larger system, Eq. (S62).** arXiv:2608.01909v3, p. 10. Let `ψ` be a
normalized finite-energy pure state of a bipartite bosonic system (Alice's modes `MA`, Bob's
modes `MB`), `a = a_i` a mode of Alice and `b = b_k` a mode of Bob, `ρ_ab` the two-mode marginal on
these modes, and `0 < q < t ≤ 1`. Then `E(ψ) ≥ E_F(ρ_ab)` and
`E_F(ρ_ab) ≥ ℰ(q) − λ_{q,t}[⟨D̂_t⟩_ψ − d_t(q)]`, with `D̂_t = (ta − b†)†(ta − b†)`; the second
inequality is stated in `[0, ∞]` as `E_F(ρ_ab) + λ_{q,t} ⟨D̂_t⟩_ψ ≥ ℰ(q) + λ_{q,t} d_t(q)`. -/
theorem eq_S62 {MA MB : Type} [Fintype MA] [Fintype MB] [DecidableEq MA] [DecidableEq MB]
    (ψ : BiIdx MA MB → ℂ) (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) (i : MA) (k : MB)
    (q t : ℝ) (hq : 0 < q) (hqt : q < t) (ht : t ≤ 1) :
    EF (pairMarginal (pureMat ψ) i k) ≤ entEntropy ψ ∧
      ENNReal.ofReal (calE q + lam q t * dt t q) ≤
        EF (pairMarginal (pureMat ψ) i k) + ENNReal.ofReal (lam q t) * eprExp false t i k ψ := by sorry

end AdessoEoF
