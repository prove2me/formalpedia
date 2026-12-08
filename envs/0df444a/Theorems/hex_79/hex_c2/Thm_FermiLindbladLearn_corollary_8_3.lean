-- Prove2me | Theorems.hex_79.hex_c2.Thm_FermiLindbladLearn_corollary_8_3
-- name    : FermiLindbladLearn.corollary_8_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:59.866733+00:00
-- url     : https://prove2.me/theorems/79c26ca2-d4ac-5f25-a431-5d86c3534d47
-- title:
--   Corollary 8.3 — local prediction by finite-volume reconstruction on $B_{\mathrm{in}}=B_R(U)$ with data in $B_{\mathrm{out}}=B_{5r+3}(B_{\mathrm{in}})$
-- statement:
--   Under the assumptions of Theorem 6.5, fix a nonempty region $U$, $t>0$, $\delta\in(0,1)$, an integer $R\ge r$ and $0<\varepsilon_{\mathrm{loc}}\le\bar\alpha$; $B_{\mathrm{in}}=B_R(U)$, $B_{\mathrm{out}}=B_{5r+3}(B_{\mathrm{in}})$. Restricting the geometric protocol to the curves needed for the coefficients in $B_{\mathrm{in}}$ and fitting a valid generator $\hat{\mathcal L}_{B_{\mathrm{in}}}$ on supports $e\subseteq B_{\mathrm{in}}$ with $|e|\le k$, $\mathrm{diam}_G(e)\le r$: with probability at least $1-\delta$ its coefficients approximate those of $\mathcal L^{\mathrm{can}}_{B_{\mathrm{in}}}$ to entrywise error $\varepsilon_{\mathrm{loc}}$ and, for a constant $C=C(k,r,\Delta)$, $\sup_{O\in A^+_U,O=O^\dagger,\|O\|\le1}\|e^{t\mathcal L^\dagger}(O)-e^{t\hat{\mathcal L}^\dagger_{B_{\mathrm{in}}}}(O)\|\le C|U|te^{C\bar\alpha t}(\varepsilon_{\mathrm{loc}}+\bar\alpha e^{-(R-r)})$ (93). This requires $N\le C[1+\bar\alpha^2\varepsilon_{\mathrm{loc}}^{-2}]\log(2|B_{\mathrm{out}}|/\delta)(1+\log(1+\bar\alpha/\varepsilon_{\mathrm{loc}}))^C$ samples (94) and at most $C|B_{\mathrm{out}}|$ local readouts per sample; preparations and measurements are supported in $B_{\mathrm{out}}$ (all other modes maximally mixed), and each sample evolves the full system for its prescribed $t_i\le(4k\bar\alpha)^{-1}$, independently of $t$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\tilde{\mathcal O}_{\mathrm{params}}(f)$ → $C\,f\,(1+\log(1+\bar\alpha/\varepsilon_{\mathrm{loc}}))^C$ with one constant $C$ depending only on the subscript parameters, fixed before all other quantities; reason: standing assumption S8 of the brief: the theorem says $\tilde{\mathcal O}$ hides polylogarithmic interpolation factors (Proposition F.3's degree, which grows with the accuracy ratio) and constants fixed by the displayed parameters
--   - reading: $\log(|B_{\mathrm{out}}|/\delta)$ → $\log(2|B_{\mathrm{out}}|/\delta)$; reason: standing assumption S9: at $|B_{\mathrm{out}}|=1$, $\delta\to1$ the printed factor tends to $0$ and would force zero samples, which no protocol achieves; $\log(2|B_{\mathrm{out}}|/\delta)\le 2\log(|B_{\mathrm{out}}|/\delta)$ once $|B_{\mathrm{out}}|/\delta\ge2$
--   - reading: the geometric protocol restricted to the curves needed for $B_{\mathrm{in}}$ → a `Protocol` (a fixed list of samples whose settings are drawn independently and uniformly from finite seed sets, Born-rule outcomes under the evolution, a classical output map), chosen before the unknown generator, all of whose settings satisfy `PairBlockSetting` and `BlocksWithin` the extended blocks `W(S) = S ∪ X₁(S) ∪ X₂(S) ∪ X₃(S)` of the regions of the marker assignment (so every block is local); reason: Assumptions 5.1 and 5.4 made explicit; the paper's protocols use finite uniform randomness and fixed per-sample times, so they are of this form
--   - encoding: all evolution times lie in $[0,(4k\bar\alpha)^{-1}]$, no control during evolution → `P.TimesIn (4kᾱ)⁻¹`; each sample of a `Protocol` is one uninterrupted evolution for its preassigned time; reason: same requirement
--   - reading: a marker assignment satisfying Assumption 6.1 is known or constructible from $G$ → the marker assignment `X` is an input quantified before the protocol, with `MarkerPacking G k r X`; the degree bound is `MaxDegLE G Δ`; reason: known or constructible means the learner has it; quantifying over every admissible assignment covers both
--   - encoding: $\mathcal L$ admits a decomposition as in Definition 3.1 (fixed, not supplied) → a decomposition `D : Decomp m` quantified after the protocol, with `gen D` the generator; reason: the learner never sees the decomposition: it is universally quantified after the protocol (quantifier order S7)
--   - encoding: $\hat{\mathcal L}_{B_{\mathrm{in}}}$ extended by idle modes as in (22) when compared with the full-system evolution → a full-system generator `InLgeoOn G k r B_in` (every nonzero term supported in $B_{\mathrm{in}}$); reason: a local generator on $B_{\mathrm{in}}$ acting on the full algebra is exactly its extension
--   - encoding: one constant $C$ for (93), (94) and the readout bound → one existential $C=C(k,r,\Delta)$; reason: the brief's reading
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Corollary 8.3, p. 31

import Mathlib
import Definitions.hex_ec.hex_d4.Def_FermiLindbladLearn_Geometry
import Definitions.hex_f4.hex_2a.Def_FermiLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 8.3 (Local prediction by finite-volume reconstruction), arXiv:2610.00448v1,
pp. 31–32. Under the assumptions of Theorem 6.5, fix a nonempty region `U`, `t > 0`, `δ ∈ (0,1)`,
an integer `R ≥ r` and `0 < ε_loc ≤ ᾱ`; `B_in = B_R(U)`, `B_out = B_{5r+3}(B_in)`. There is
`C = C(k, r, Δ)` and a nonadaptive protocol whose preparations and measurements are supported in
`B_out` (all other modes maximally mixed; each sample evolves the full system for a preassigned
`t_i ≤ (4kᾱ)^{−1}`, independent of `t`), with `N ≤ C[1 + ᾱ²ε_loc^{−2}] log(2|B_out|/δ)
(1 + log(1 + ᾱ/ε_loc))^C` samples (94) and at most `C|B_out|` local readouts per sample, followed
by a fit `L̂_{B_in}` on supports `e ⊆ B_in` with `|e| ≤ k`, `diam_G(e) ≤ r`, such that with
probability at least `1 − δ`: `L̂_{B_in}` is a valid generator whose coefficients are within
`ε_loc` (entrywise) of those of the canonical restriction `L^{can}_{B_in}` (92), and
`sup_{O ∈ A^+_U, O = O†, ‖O‖ ≤ 1} ‖e^{tL†}(O) − e^{tL̂†_{B_in}}(O)‖ ≤
C|U| t e^{Cᾱt}(ε_loc + ᾱe^{−(R−r)})` (93). -/
theorem corollary_8_3 (k r Δ : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ G : SimpleGraph (Fin m), MaxDegLE G Δ →
      ∀ X : Finset (Fin m) → Fin 3 → Fin m, MarkerPacking G k r X →
      ∀ (abar : ℝ), 0 < abar → ∀ (U : Finset (Fin m)), U.Nonempty → ∀ t δ : ℝ, 0 < t →
        0 < δ → δ < 1 → ∀ R : ℕ, r ≤ R → ∀ εloc : ℝ, 0 < εloc → εloc ≤ abar →
        ∃ P : Protocol m (SOp m), P.Uses (fun s => PairBlockSetting s ∧
          BlocksWithin {W | ∃ S, IsRegion G k r S ∧ W = Wblock X S} s) ∧ P.TimesIn (4 * k * abar)⁻¹ ∧
          P.SupportedIn (ball G (5 * r + 3) (ball G R U)) ∧
          (∀ i ω, ((P.setting i ω).meas.card : ℝ) ≤ C * (ball G (5 * r + 3) (ball G R U)).card) ∧
          (P.N : ℝ) ≤ C * (1 + abar ^ 2 / εloc ^ 2) *
            Real.log (2 * (ball G (5 * r + 3) (ball G R U)).card / δ) *
            (1 + Real.log (1 + abar / εloc)) ^ C ∧
          ∀ D : Decomp m, GeoLocal G k r D → StrengthLE D abar →
            1 - δ ≤ succProb P (gen D) (fun Lh => InLgeoOn G k r (ball G R U) Lh ∧
              CoeffClose k εloc (coeffs Lh) (coeffs (canRestrict (ball G R U) (gen D))) ∧
              ∀ O : MOp m, InAlg U O → IsEven O → O.IsHermitian → opNorm O ≤ 1 →
                opNorm (app (heis (gen D) t) O - app (heis Lh t) O) ≤
                  C * U.card * t * Real.exp (C * abar * t) *
                    (εloc + abar * Real.exp (-((R : ℝ) - r)))) := by sorry

end FermiLindbladLearn
