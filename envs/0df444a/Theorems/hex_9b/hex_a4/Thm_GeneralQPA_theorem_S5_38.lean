-- Prove2me | Theorems.hex_9b.hex_a4.Thm_GeneralQPA_theorem_S5_38
-- name    : GeneralQPA.theorem_S5_38
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:31.955382+00:00
-- url     : https://prove2.me/theorems/9ba4d165-cba8-5098-9bd7-294597c27f99
-- title:
--   Theorem S5.38 — nonasymptotic one-site utility bound (Eq. (16))
-- statement:
--   Under the assumptions of Theorem S5.37 ($d\ge2$, $m\ge1$, sorted $p$ with $p_k$ nondegenerate, $n\ge N$ with $N$ as in Lemma S5.36), the worst-case one-site utility of the overhang-removal protocol, ${}^k\mathcal F_{\mathrm{one}}=\inf_{\rho\in X}F(\psi_k,\operatorname{Tr}_{2,\dots,m}\mathcal T(\rho^{\otimes n}))$, satisfies
--
--   $$ {}^k\mathcal F_{\mathrm{one}}\ge1-\frac{1}{nD_{k,\min}}\sum_{i\ne k}\frac{p_i}{|D_{k,i}|}-R_{\mathrm{one}},\qquad R_{\mathrm{one}}\le\frac{4\sqrt{\ln n}}{n^{3/2}}\Big(1+6\frac1{D_{k,\min}^2}\sum_{i\ne k}\frac{p_i}{|D_{k,i}|}\Big),$$
--
--   which is the bound of Theorem S5.37 with $m$ replaced by $1$ in the leading and remainder terms.
--
--   Differences from the source:
--   - reading: kF_one = inf_{ρ∈X} F(ψ_k, Tr_{2,…,m} T(ρ^{⊗n})) → infimum over U ∈ SU(d) with ψ_k = U|k⟩⟨k|U†; reason: as in Theorem S5.37
--   - encoding: the overhang-removal protocol and D_{k,min} → as in Theorem S5.37; reason: see there
--   - encoding: every local dimension d → hypothesis 2 ≤ d; reason: D_{k,min}, N_0 undefined for d = 1
--   - encoding: 'kF_one ≥ 1 − … − R_one where R_one ≤ …' → ∃ R_one with both inequalities; reason: the same statement
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S5.38, p. 66 (PDF 82)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S5.38 (Nonasymptotic one-site utility bound), PDF 82 (main text Eq. (16)). Under the
assumptions of Theorem S5.37 (`n ≥ N`, `N` as in Lemma S5.36 for `m` outputs), the worst-case
one-site utility of the overhang-removal protocol satisfies
`kF_one ≥ 1 − (1/(n D_{k,min})) Σ_{i≠k} p_i/|D_{k,i}| − R_one` with
`R_one ≤ (4√(ln n)/n^{3/2})(1 + 6 (1/D_{k,min}²) Σ_{i≠k} p_i/|D_{k,i}|)` (Eqs. (S500)–(S501)). -/
theorem theorem_S5_38 {d : ℕ} (hd : 2 ≤ d) (k : Fin d) (m : ℕ) (hm : 1 ≤ m) (p : Fin d → ℝ)
    (hp : IsSortedSpectrum p) (hk : IsNondegAt p k) (n : ℕ) (hn : thresholdN p k m ≤ n) :
    ∃ Rone : ℝ,
      1 - 1 / (n * DkMin p k) * ∑ i ∈ Finset.univ.erase k, p i / |specGap p k i| - Rone ≤
          worstOneSite k n m p (overhangProtocol d k n m) ∧
        Rone ≤ 4 * Real.sqrt (Real.log n) / (n : ℝ) ^ ((3 : ℝ) / 2) *
          (1 + 6 * (1 / DkMin p k ^ 2) * ∑ i ∈ Finset.univ.erase k, p i / |specGap p k i|) := by sorry

end GeneralQPA
