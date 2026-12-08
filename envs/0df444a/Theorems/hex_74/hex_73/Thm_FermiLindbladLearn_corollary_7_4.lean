-- Prove2me | Theorems.hex_74.hex_73.Thm_FermiLindbladLearn_corollary_7_4
-- name    : FermiLindbladLearn.corollary_7_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:40:11.281551+00:00
-- url     : https://prove2.me/theorems/74739d3c-a9e7-58ca-b548-4973ae050af5
-- title:
--   Corollary 7.4 — dense all-to-all recovery in local coefficient norm and in diamond norm
-- statement:
--   Let $\mathcal L\in\mathbb L_k$ have a local decomposition of strength at most the supplied $\bar\alpha>0$. Under the ancillary access of Theorem 7.2, without any degree or tail assumption, its coefficients are estimated with $\|\tilde x-x\|_{\mathrm{loc},1}\le\varepsilon_\chi$ using $\le C_k\bar\alpha^2m^{2k-2+\lfloor k/2\rfloor}\varepsilon_\chi^{-2}\log(2m/\delta)(1+\log(1+m\bar\alpha/\varepsilon_\chi))^{C_k}$ samples (86) for $0<\varepsilon_\chi\le\bar\alpha$; the local-norm fit (85) instead returns a valid $\hat{\mathcal L}\in\mathbb L_k$ with $\|\hat{\mathcal L}-\mathcal L\|_\diamond\le\varepsilon_\diamond$ using $\le C_k\bar\alpha^2m^{2k+\lfloor k/2\rfloor}\varepsilon_\diamond^{-2}\log(2m/\delta)(1+\log(1+m\bar\alpha/\varepsilon_\diamond))^{C_k}$ samples (87) for $0<\varepsilon_\diamond\le m\bar\alpha$. Each guarantee holds with probability at least $1-\delta$; both protocols are nonadaptive, use $m$ idle ancillary modes and evolution times at most $(4k\bar\alpha)^{-1}$, and apply no control during evolution.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\tilde{\mathcal O}_{\mathrm{params}}(f)$ → $C\,f\,(1+\log(1+m\bar\alpha/\varepsilon_\chi\text{ (resp. }m\bar\alpha/\varepsilon_\diamond)))^C$ with one constant $C$ depending only on the subscript parameters, fixed before all other quantities; reason: standing assumption S8 of the brief: the theorem says $\tilde{\mathcal O}$ hides polylogarithmic interpolation factors (Proposition F.3's degree, which grows with the accuracy ratio) and constants fixed by the displayed parameters
--   - reading: $\log(m/\delta)$ → $\log(2m/\delta)$; reason: standing assumption S9: at $m=1$, $\delta\to1$ the printed factor tends to $0$ and would force zero samples, which no protocol achieves; $\log(2m/\delta)\le 2\log(m/\delta)$ once $m/\delta\ge2$
--   - reading: the ancillary access of Theorem 7.2 → a `Protocol` (a fixed list of samples whose settings are drawn independently and uniformly from finite seed sets, Born-rule outcomes under the evolution, a classical output map), chosen before the unknown generator, all of whose settings satisfy `AncSetting m`; reason: Assumptions 5.1 and 5.4 made explicit; the paper's protocols use finite uniform randomness and fixed per-sample times, so they are of this form
--   - encoding: all evolution times lie in $[0,(4k\bar\alpha)^{-1}]$, no control during evolution → `P.TimesIn (4kᾱ)⁻¹`; each sample of a `Protocol` is one uninterrupted evolution for its preassigned time; reason: same requirement
--   - encoding: $\mathcal L$ admits a decomposition as in Definition 3.1 (fixed, not supplied) → a decomposition `D : Decomp m` quantified after the protocol, with `gen D` the generator; reason: the learner never sees the decomposition: it is universally quantified after the protocol (quantifier order S7)
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Corollary 7.4, p. 28

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator
import Definitions.hex_f4.hex_2a.Def_FermiLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 7.4 (Dense all-to-all recovery), arXiv:2610.00448v1, pp. 28–29. Fix `k ≥ 1`. There
is `C_k` such that for every `L ∈ L_k` with a local decomposition of strength at most the supplied
`ᾱ > 0` (no degree or tail assumption), under the ancillary access of Theorem 7.2 (nonadaptive,
`m` idle ancillary modes, evolution times at most `(4kᾱ)^{−1}`, no control) and for `δ ∈ (0,1)`:
(i) for `0 < ε_χ ≤ ᾱ`, `‖x̃ − x‖_{loc,1} ≤ ε_χ` with probability `≥ 1 − δ` using
`≤ C_k ᾱ² m^{2k−2+⌊k/2⌋} ε_χ^{−2} log(2m/δ)(1 + log(1 + mᾱ/ε_χ))^{C_k}` samples (86); (ii) for
`0 < ε_◇ ≤ mᾱ`, the local-norm fit (85) returns a valid `L̂ ∈ L_k` with `‖L̂ − L‖_◇ ≤ ε_◇` with
probability `≥ 1 − δ` using `≤ C_k ᾱ² m^{2k+⌊k/2⌋} ε_◇^{−2} log(2m/δ)(1 + log(1 + mᾱ/ε_◇))^{C_k}`
samples (87). -/
theorem corollary_7_4 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ abar δ : ℝ, 0 < abar → 0 < δ → δ < 1 →
      (∀ εχ : ℝ, 0 < εχ → εχ ≤ abar →
        ∃ P : Protocol (m + m) (CoeffArray m), P.Uses (AncSetting m) ∧
          P.TimesIn (4 * k * abar)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 * (m : ℝ) ^ (2 * k - 2 + k / 2) / εχ ^ 2 *
            Real.log (2 * m / δ) * (1 + Real.log (1 + m * abar / εχ)) ^ C ∧
          ∀ D : Decomp m, IsWitness k D → StrengthLE D abar →
            1 - δ ≤ succProb P (ext m (gen D)) (fun x => locNorm k (x - coeffs (gen D)) ≤ εχ)) ∧
      (∀ εd : ℝ, 0 < εd → εd ≤ m * abar →
        ∃ P : Protocol (m + m) (SOp m), P.Uses (AncSetting m) ∧
          P.TimesIn (4 * k * abar)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 * (m : ℝ) ^ (2 * k + k / 2) / εd ^ 2 *
            Real.log (2 * m / δ) * (1 + Real.log (1 + m * abar / εd)) ^ C ∧
          ∀ D : Decomp m, IsWitness k D → StrengthLE D abar →
            1 - δ ≤ succProb P (ext m (gen D)) (fun Lh => InLk k Lh ∧ diamond (Lh - gen D) ≤ εd)) := by sorry

end FermiLindbladLearn
