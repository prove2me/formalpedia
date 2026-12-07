-- Prove2me | Theorems.hex_80.hex_3e.Thm_GeneralQPA_theorem_S5_37
-- name    : GeneralQPA.theorem_S5_37
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:30.854368+00:00
-- url     : https://prove2.me/theorems/803e9cf5-d91f-55c9-a531-f5d78277d10f
-- title:
--   Theorem S5.37 — nonasymptotic all-site utility bound for overhang removal (Eq. (14))
-- statement:
--   Let $d\ge2$, $1\le k\le d$, $m\ge1$ and let $p$ be a sorted spectrum whose $k$-th eigenvalue is nondegenerate (the other eigenvalues are arbitrary). Let $D_{k,i}=p_k-p_i$, $D_{k,\min}=\min_{i\ne k}|D_{k,i}|$, $c=12$, $N_0=8c^2D_{k,\min}^{-2}\ln(4c^2D_{k,\min}^{-2})$, and $N=\max(N_0,2m/D_{k,k+1})$ for $k<d$, $N=N_0$ for $k=d$. For every $n\ge N$, the worst-case all-site utility of the overhang-removal protocol,
--
--   $$ {}^k\mathcal F_{\mathrm{all}}=\inf_{\rho\in X}F\big(\psi_k^{\otimes m},\mathcal T(\rho^{\otimes n})\big),\qquad X=\{U\operatorname{diag}(p)U^\dagger: U\in SU(d)\},$$
--
--   with $F(\sigma,\rho)=(\operatorname{Tr}|\sqrt\sigma\sqrt\rho|)^2$ and $\psi_k$ the projector onto the $p_k$-eigenspace of $\rho$, satisfies
--
--   $$ {}^k\mathcal F_{\mathrm{all}}\ge1-\frac{m}{nD_{k,\min}}\sum_{i\ne k}\frac{p_i}{|D_{k,i}|}-R_{\mathrm{all}},\qquad R_{\mathrm{all}}\le\frac{4\sqrt{\ln n}}{n^{3/2}}\Big(1+6\frac{m}{D_{k,\min}^2}\sum_{i\ne k}\frac{p_i}{|D_{k,i}|}\Big).$$
--
--   This is the dimension-independent nonasymptotic guarantee of Eq. (14), with leading constant $1$.
--
--   **Formalization Note** The protocol is the overhang-removal channel: Schur sampling (any $U(d)$-equivariant family $B_{\varsigma,e}$ with $\sum B^\dagger B=I$), on each sector the extremal channel $\operatorname{Tr}_{[\mu]}(W\cdot W^\dagger)$ with $[\mu]$ from Definition 2 and $W$ an $SU(d)$-equivariant isometry into $W_{[m]}\otimes W_{[\mu]}$; both choices are unique up to unitaries that do not change the channel. $D_{k,\min}$ is computed as $\min_{j\in J}D_{j,j+1}$, which equals $\min_{i\ne k}|D_{k,i}|$ for a sorted spectrum.
--
--   Differences from the source:
--   - reading: kF_all = inf_{ρ∈X} F(ψ_k^{⊗m}, T(ρ^{⊗n})), X = {U diag(p) U†} → infimum over U ∈ SU(d) with ψ_k = U|k⟩⟨k|U†; reason: for nondegenerate p_k, U|k⟩⟨k|U† is the p_k-eigenprojector of U diag(p) U†
--   - encoding: the overhang-removal protocol T (Definition 2, Eq. (9), Fig. 2) → overhangProtocol (Schur-sampling family and per-sector SU(d)-intertwiners chosen by Classical.choose); reason: the channel does not depend on these choices (multiplicity-free decompositions)
--   - encoding: D_{k,min} = min_{i≠k} |D_{k,i}| (Eq. (14)) = min_{j∈J} D_{j,j+1} (Lemma S5.36) → DkMin = min_{j∈J} D_{j,j+1}; reason: equal for a sorted spectrum
--   - encoding: every local dimension d → hypothesis 2 ≤ d; reason: for d = 1 the minimum D_{k,min} is over an empty set and N_0 is undefined (the fidelity is trivially 1)
--   - encoding: 'kF_all ≥ 1 − … − R_all where R_all ≤ …' → ∃ R_all with both inequalities; reason: the same statement
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S5.37, p. 66 (PDF 82)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S5.37 (Nonasymptotic all-site utility bound), PDF 82 — the goal. For every `d ≥ 2`,
target `k`, `m ≥ 1`, sorted spectrum `p` with `p_k` nondegenerate (other eigenvalues arbitrary),
and `n ≥ N` (Lemma S5.36: `c = 12`, `N_0 = 8c² D_{k,min}^{−2} ln(4c² D_{k,min}^{−2})`,
`N = max(N_0, 2m/D_{k,k+1})` for `k < d`, `N = N_0` for `k = d`), the worst-case all-site utility of
the overhang-removal protocol satisfies
`kF_all ≥ 1 − (m/(n D_{k,min})) Σ_{i≠k} p_i/|D_{k,i}| − R_all` with
`R_all ≤ (4√(ln n)/n^{3/2})(1 + 6 (m/D_{k,min}²) Σ_{i≠k} p_i/|D_{k,i}|)` (Eqs. (S497)–(S498)). -/
theorem theorem_S5_37 {d : ℕ} (hd : 2 ≤ d) (k : Fin d) (m : ℕ) (hm : 1 ≤ m) (p : Fin d → ℝ)
    (hp : IsSortedSpectrum p) (hk : IsNondegAt p k) (n : ℕ) (hn : thresholdN p k m ≤ n) :
    ∃ Rall : ℝ,
      1 - (m : ℝ) / (n * DkMin p k) * ∑ i ∈ Finset.univ.erase k, p i / |specGap p k i| - Rall ≤
          worstAllSite k n m p (overhangProtocol d k n m) ∧
        Rall ≤ 4 * Real.sqrt (Real.log n) / (n : ℝ) ^ ((3 : ℝ) / 2) *
          (1 + 6 * ((m : ℝ) / DkMin p k ^ 2) * ∑ i ∈ Finset.univ.erase k, p i / |specGap p k i|) := by sorry

end GeneralQPA
