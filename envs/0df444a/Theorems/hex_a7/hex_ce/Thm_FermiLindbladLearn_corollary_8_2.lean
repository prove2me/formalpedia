-- Prove2me | Theorems.hex_a7.hex_ce.Thm_FermiLindbladLearn_corollary_8_2
-- name    : FermiLindbladLearn.corollary_8_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:05.912485+00:00
-- url     : https://prove2.me/theorems/a7ceed67-bcc5-5ec3-a4ea-53e908294f66
-- title:
--   Corollary 8.2 — simultaneous local-observable prediction $d_{q,t}(\mathcal L,\hat{\mathcal L})\le\varepsilon$ and reduced states
-- statement:
--   Under the assumptions of Theorem 6.5, fix $q\in\{1,\dots,m\}$, $t>0$ and $\varepsilon,\delta\in(0,1)$. The geometric protocol and semidefinite fit return, with probability at least $1-\delta$, a valid $\hat{\mathcal L}\in\mathbb L^{\mathrm{geo}}_{k,r}$ with $d_{q,t}(\mathcal L,\hat{\mathcal L})\le\varepsilon$, using $N\le C[1+\bar\alpha^2q^2t^2e^{2k2^k\bar\alpha t}\varepsilon^{-2}]\log(2m/\delta)(1+\log(1+\bar\alpha qte^{k2^k\bar\alpha t}/\varepsilon))^C$ samples (91), $C=C(k,r,\Delta)$. The guarantee holds simultaneously for all even observables on at most $q$ modes, and for every parity-invariant initial state all corresponding reduced states are predicted with trace-norm error at most $\varepsilon$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\tilde{\mathcal O}_{\mathrm{params}}(f)$ → $C\,f\,(1+\log(1+\bar\alpha qte^{k2^k\bar\alpha t}/\varepsilon))^C$ with one constant $C$ depending only on the subscript parameters, fixed before all other quantities; reason: standing assumption S8 of the brief: the theorem says $\tilde{\mathcal O}$ hides polylogarithmic interpolation factors (Proposition F.3's degree, which grows with the accuracy ratio) and constants fixed by the displayed parameters
--   - reading: $\log(m/\delta)$ → $\log(2m/\delta)$; reason: standing assumption S9: at $m=1$, $\delta\to1$ the printed factor tends to $0$ and would force zero samples, which no protocol achieves; $\log(2m/\delta)\le 2\log(m/\delta)$ once $m/\delta\ge2$
--   - reading: the geometric protocol of Theorem 6.5 → a `Protocol` (a fixed list of samples whose settings are drawn independently and uniformly from finite seed sets, Born-rule outcomes under the evolution, a classical output map), chosen before the unknown generator, all of whose settings satisfy `PairBlockSetting` and `BlocksWithin` the extended blocks `W(S) = S ∪ X₁(S) ∪ X₂(S) ∪ X₃(S)` of the regions of the marker assignment (so every block is local); reason: Assumptions 5.1 and 5.4 made explicit; the paper's protocols use finite uniform randomness and fixed per-sample times, so they are of this form
--   - encoding: all evolution times lie in $[0,(4k\bar\alpha)^{-1}]$, no control during evolution → `P.TimesIn (4kᾱ)⁻¹`; each sample of a `Protocol` is one uninterrupted evolution for its preassigned time; reason: same requirement
--   - reading: a marker assignment satisfying Assumption 6.1 is known or constructible from $G$ → the marker assignment `X` is an input quantified before the protocol, with `MarkerPacking G k r X`; the degree bound is `MaxDegLE G Δ`; reason: known or constructible means the learner has it; quantifying over every admissible assignment covers both
--   - encoding: $\mathcal L$ admits a decomposition as in Definition 3.1 (fixed, not supplied) → a decomposition `D : Decomp m` quantified after the protocol, with `gen D` the generator; reason: the learner never sees the decomposition: it is universally quantified after the protocol (quantifier order S7)
--   - encoding: reduced states of a parity-invariant state on $U$ → `redState U σ`, the density operator on the abstract $|U|$-mode Fock space with $\mathrm{tr}[\sigma_U\Gamma'_A]=\mathrm{tr}[\sigma\Gamma_A]$, compared in trace norm; reason: the brief's declared representation of reduced states
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Corollary 8.2, p. 31

import Mathlib
import Definitions.hex_ec.hex_d4.Def_FermiLindbladLearn_Geometry
import Definitions.hex_f4.hex_2a.Def_FermiLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 8.2 (Simultaneous local-observable prediction), arXiv:2610.00448v1, p. 31. Under the
assumptions of Theorem 6.5, fix `q ∈ {1, …, m}`, `t > 0` and `ε, δ ∈ (0, 1)`. There is
`C = C(k, r, Δ)` such that the geometric protocol and semidefinite fit return, with probability at
least `1 − δ`, a valid `L̂ ∈ L^{geo}_{k,r}` with `d_{q,t}(L, L̂) ≤ ε`, using
`N ≤ C [1 + ᾱ² q² t² e^{2k2^kᾱt} ε^{−2}] log(2m/δ) (1 + log(1 + ᾱ q t e^{k2^kᾱt}/ε))^C` samples
(91); on the same event, for every parity-invariant initial state all reduced states on at most `q`
modes are predicted with trace-norm error at most `ε`. -/
theorem corollary_8_2 (k r Δ : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ G : SimpleGraph (Fin m), MaxDegLE G Δ →
      ∀ X : Finset (Fin m) → Fin 3 → Fin m, MarkerPacking G k r X →
      ∀ (abar : ℝ), 0 < abar → ∀ (q : ℕ), 1 ≤ q → q ≤ m → ∀ t ε δ : ℝ, 0 < t → 0 < ε → ε < 1 →
        0 < δ → δ < 1 →
        ∃ P : Protocol m (SOp m), P.Uses (fun s => PairBlockSetting s ∧
          BlocksWithin {W | ∃ S, IsRegion G k r S ∧ W = Wblock X S} s) ∧ P.TimesIn (4 * k * abar)⁻¹ ∧
          (P.N : ℝ) ≤ C * (1 + abar ^ 2 * (q : ℝ) ^ 2 * t ^ 2 *
              Real.exp (2 * k * 2 ^ k * abar * t) / ε ^ 2) * Real.log (2 * m / δ) *
            (1 + Real.log (1 + abar * q * t * Real.exp (k * 2 ^ k * abar * t) / ε)) ^ C ∧
          ∀ D : Decomp m, GeoLocal G k r D → StrengthLE D abar →
            1 - δ ≤ succProb P (gen D) (fun Lh => InLgeo G k r Lh ∧
              PredErrLE q t (gen D) Lh ε ∧
              ∀ ρ : MOp m, IsDensity ρ → IsEven ρ → ∀ U : Finset (Fin m), U.card ≤ q →
                QAlgorithms.traceNorm (redState U (app (evolution (gen D) t) ρ) -
                  redState U (app (evolution Lh t) ρ)) ≤ ε) := by sorry

end FermiLindbladLearn
