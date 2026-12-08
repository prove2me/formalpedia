-- Prove2me | Theorems.hex_b0.hex_72.Thm_FermiLindbladLearn_theorem_C_4
-- name    : FermiLindbladLearn.theorem_C_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:50.904376+00:00
-- url     : https://prove2.me/theorems/b072efc8-ceb4-5ea6-8c15-b0154c288eca
-- title:
--   Theorem C.4 — learning exponentially decaying fermionic Lindbladians on general graphs: sample counts (110), (112), access and costs
-- statement:
--   There is a constant $c_{k,0}>0$ (and a constant $C_k\ge1$ for $B_{k,R}$ and all $\mathcal O_k$, $\tilde{\mathcal O}_k$), depending only on $k$, such that the following holds for every graph $G$ on $m$ modes, scales $R,L\ge1$ with Assumption C.1, supplied $\bar\alpha,\mu>0$ and $\delta\in(0,1)$ ($n=n_{k,R}$, $V=V(R)$). For $0<\varepsilon_\chi\le\bar\alpha$ with $B_{k,R}\bar\alpha(e^{-\mu R}+e^{-\mu L})\le c_{k,0}\varepsilon_\chi$ (109), all coefficients are recovered to entrywise error $\varepsilon_\chi$ with probability at least $1-\delta$ using $N_{\mathrm{coeff}}\le C_kK_{\mathrm{col}}\bar\alpha^2B_{k,R}^2\varepsilon_\chi^{-2}\log(2n/\delta)(1+\log(1+B_{k,R}\bar\alpha/\varepsilon_\chi))^{C_k}$ samples (110), for every $\mathcal L$ with the exponentially decaying $k$-body decomposition of Definition 6.8. For $0<\varepsilon_\diamond\le m\bar\alpha$ with $\bar\alpha(e^{-\mu R}+e^{-\mu L})\le c_{k,0}\varepsilon_\diamond/(mV^{2(k-1)})$ (111), solving (97) over the candidate blocks $1\le|e|\le k$, $\mathrm{diam}_G(e)\le R$ to any tolerance $0<\varepsilon_{\mathrm{SDP}}\le\min\{1,c_{k,0}\varepsilon_\diamond/n\}$ outputs, with probability at least $1-\delta$, a valid generator with interaction range at most $R$ and $\|\hat{\mathcal L}-\mathcal L\|_\diamond\le\varepsilon_\diamond$ using $N_\diamond\le C_kK_{\mathrm{col}}\bar\alpha^2m^2V^{4(k-1)}\varepsilon_\diamond^{-2}\log(2n/\delta)(1+\log(1+mV\bar\alpha/\varepsilon_\diamond))^{C_k}$ samples (112). Both protocols are nonadaptive and use only even preparations and measurements on system modes, with evolution times at most $(4k\bar\alpha)^{-1}$ (hence $T_{\mathrm{evol}}\le N(4k\bar\alpha)^{-1}$, (39)) and no control. Streaming costs $\tilde{\mathcal O}_k(nN)$ operations, calibration and inversion cost $\mathcal O_k(n)$. The restricted SDP has $\mathcal O_k(n)$ PSD blocks of dimension at most $4^k$ and, for rational data, can be solved to tolerance $\varepsilon_{\mathrm{SDP}}$ in time polynomial in its input size and $\log(V(R)/\varepsilon_{\mathrm{SDP}})$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\tilde{\mathcal O}_{\mathrm{params}}(f)$ → $C\,f\,(1+\log(1+B_{k,R}\bar\alpha/\varepsilon_\chi\text{ (resp. }mV(R)\bar\alpha/\varepsilon_\diamond)))^C$ with one constant $C$ depending only on the subscript parameters, fixed before all other quantities; reason: standing assumption S8 of the brief: the theorem says $\tilde{\mathcal O}$ hides polylogarithmic interpolation factors (Proposition F.3's degree, which grows with the accuracy ratio) and constants fixed by the displayed parameters
--   - reading: $\log(n_{k,R}/\delta)$ → $\log(2n_{k,R}/\delta)$; reason: standing assumption S9: at $n_{k,R}=1$, $\delta\to1$ the printed factor tends to $0$ and would force zero samples, which no protocol achieves; $\log(2n_{k,R}/\delta)\le 2\log(n_{k,R}/\delta)$ once $n_{k,R}/\delta\ge2$
--   - reading: nonadaptive protocols using only even preparations and measurements on system modes (the pair-block frames of Assumption C.1) → a `Protocol` (a fixed list of samples whose settings are drawn independently and uniformly from finite seed sets, Born-rule outcomes under the evolution, a classical output map), chosen before the unknown generator, all of whose settings satisfy `PairBlockSetting` and `BlocksWithin` the extended blocks `W(S)` of the regions of Assumption C.1 (the pair-block frames run only on these blocks); reason: Assumptions 5.1 and 5.4 made explicit; the paper's protocols use finite uniform randomness and fixed per-sample times, so they are of this form
--   - encoding: all evolution times lie in $[0,(4k\bar\alpha)^{-1}]$, no control during evolution → `P.TimesIn (4kᾱ)⁻¹`; each sample of a `Protocol` is one uninterrupted evolution for its preassigned time; reason: same requirement
--   - encoding: $\mathcal L$ admits a decomposition as in Definition 3.1 (fixed, not supplied) → a decomposition `D : Decomp m` quantified after the protocol, with `gen D` the generator; reason: the learner never sees the decomposition: it is universally quantified after the protocol (quantifier order S7)
--   - reading: solve (97) with the candidate blocks to tolerance $\varepsilon_{\mathrm{SDP}}$ → for every tolerance in the range and every fit map returning feasible points of the candidate-block program with objective within $\varepsilon_{\mathrm{SDP}}$ of its optimum, the post-processed protocol succeeds; reason: any solver meeting the tolerance is allowed
--   - reading: streaming costs $\tilde{\mathcal O}_k(n_{k,R}N)$ operations, calibration and inversion cost $\mathcal O_k(n_{k,R})$ → the output map factors as the truncated inversion of Lemma C.3 after a streaming map to derivative estimates; straight-line real-RAM programs of length $\le C_kn N(1+\log(\cdot))^{C_k}$ and $\le C_kn$ compute the two maps (fixed register layouts); reason: declared unit-cost real-RAM model; the paper names no machine
--   - reading: for rational data, solvable to tolerance $\varepsilon_{\mathrm{SDP}}$ in time polynomial in the input size and $\log(V(R)/\varepsilon_{\mathrm{SDP}})$ → a polynomial-time Turing machine on the binary encoding of rational instances (containing $\varepsilon_{\mathrm{SDP}}$, $\bar\alpha$ and the candidate list) returns an exactly feasible rational point whose objective is within $\varepsilon_{\mathrm{SDP}}$ of that of every valid comparison generator with candidate supports and strength at most $\bar\alpha$; reason: declared bit model; the tolerance is the one Appendix A.2 certifies (relative to the true decomposition, which lies in the bounded region); $\log V(R)\le\log m$ is at most the input size
--   - encoding: $\mathcal O_k(n_{k,R})$ constant-dimensional PSD blocks → $2\cdot\#\{\text{candidate blocks}\}\le C_kn_{k,R}$ and $|\mathcal I_{e,p}|\le4^k$; reason: the block count and dimension of the restricted program
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Theorem C.4, p. 39

import Mathlib
import Definitions.hex_dd.hex_f8.Def_FermiLindbladLearn_Cost

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Theorem C.4 (Learning exponentially decaying fermionic Lindbladians), arXiv:2610.00448v1,
pp. 39–40. There are constants `c_{k,0} > 0` and `C_k ≥ 1` (the constant of `B_{k,R}` and of all
`𝒪_k`, `𝒪̃_k`), depending only on `k`, such that for every graph `G` on `m` modes, integer scales
`R, L ≥ 1` with Assumption C.1 (markers and a supplied coloring with `K_col(R, L)` colors), every
supplied `ᾱ, μ > 0` and `δ ∈ (0, 1)`, with `n = n_{k,R}`, `V = V(R)`, `T = (4kᾱ)^{−1}`:
* (coefficients) for `0 < ε_χ ≤ ᾱ` with `B_{k,R} ᾱ(e^{−μR} + e^{−μL}) ≤ c_{k,0} ε_χ` (109) there is
  a nonadaptive protocol (even pair-block operations on system modes inside the extended blocks
  `W(S)` of Assumption C.1, times in `[0, T]`, hence
  `T_evol ≤ NT` (39)) with
  `N_coeff ≤ C_k K_col ᾱ² B_{k,R}² ε_χ^{−2} log(2n/δ)(1 + log(1 + B_{k,R}ᾱ/ε_χ))^{C_k}` (110)
  recovering all coefficients to entrywise error `ε_χ` with probability `≥ 1 − δ` for every `L`
  with an exponentially decaying `k`-body decomposition (Definition 6.8); its output is the
  truncated inversion of Lemma C.3 applied to streamed derivative estimates, with streaming cost
  `≤ C_k n N (1 + log(1 + B_{k,R}ᾱ/ε_χ))^{C_k}` and calibration-and-inversion cost `≤ C_k n`
  (straight-line real-RAM operations);
* (diamond) for `0 < ε_◇ ≤ mᾱ` with `ᾱ(e^{−μR} + e^{−μL}) ≤ c_{k,0} ε_◇/(m V^{2(k−1)})` (111) and
  every tolerance `0 < ε_SDP ≤ min{1, c_{k,0} ε_◇/n}`, there is such a protocol with
  `N_◇ ≤ C_k K_col ᾱ² m² V^{4(k−1)} ε_◇^{−2} log(2n/δ)(1 + log(1 + mVᾱ/ε_◇))^{C_k}` (112) such that
  solving (97) over the candidate blocks `1 ≤ |e| ≤ k`, `diam_G(e) ≤ R` to tolerance `ε_SDP`
  outputs, with probability `≥ 1 − δ`, a valid `L̂ ∈ L^{geo}_{k,R}` with `‖L̂ − L‖_◇ ≤ ε_◇`, with the
  same streaming and inversion costs;
* the restricted SDP has `𝒪_k(n)` PSD blocks, each of dimension at most `4^k`;
* (declared bit model) for rational data it can be solved to tolerance `ε_SDP` (an exactly
  feasible rational point within `ε_SDP` of the objective of any valid comparison generator with
  candidate supports and strength `≤ ᾱ`) by a Turing machine in time polynomial in the input
  size, which contains `log(V(R)/ε_SDP)`. -/
theorem theorem_C_4 (k : ℕ) (hk : 1 ≤ k) :
    ∃ c0 C : ℝ, 0 < c0 ∧ 1 ≤ C ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (X : Finset (Fin m) → Fin 3 → Fin m) (K : ℕ) (col : Finset (Fin m) → Fin K),
      AssumptionC1 G k R L X K col →
      ∀ abar μ δ : ℝ, 0 < abar → 0 < μ → 0 < δ → δ < 1 →
      (∀ εχ : ℝ, 0 < εχ → εχ ≤ abar →
        BkR C G k R * abar * (Real.exp (-μ * R) + Real.exp (-μ * L)) ≤ c0 * εχ →
        ∃ P : Protocol m (CoeffArray m), P.Uses (fun s => PairBlockSetting s ∧
          BlocksWithin {W | ∃ S, IsRegion G k R S ∧ W = Wblock X S} s) ∧
          P.TimesIn (4 * k * abar)⁻¹ ∧ P.TotalTimeLE (P.N * (4 * k * abar)⁻¹) ∧
          (P.N : ℝ) ≤ C * K * abar ^ 2 * BkR C G k R ^ 2 / εχ ^ 2 *
            Real.log (2 * nkR G k R / δ) * (1 + Real.log (1 + BkR C G k R * abar / εχ)) ^ C ∧
          (∀ D : Decomp m, IsWitness k D → ExpTail G D abar μ →
            1 - δ ≤ succProb P (gen D) (fun x => CoeffClose k εχ x (coeffs (gen D)))) ∧
          ∃ stream : P.Record → DerivEst m,
            (∀ ρ, P.output ρ = truncInvert G k R (stream ρ)) ∧
            SLPComputes (encRecord P) decDeriv (DerivAgree G k R) stream
              (C * nkR G k R * P.N * (1 + Real.log (1 + BkR C G k R * abar / εχ)) ^ C) ∧
            SLPComputes encDeriv decCoeff (CoeffClose k 0) (truncInvert G k R)
              (C * nkR G k R)) ∧
      (∀ εd : ℝ, 0 < εd → εd ≤ m * abar →
        abar * (Real.exp (-μ * R) + Real.exp (-μ * L)) ≤
          c0 * εd / (m * (Vball G R : ℝ) ^ (2 * (k - 1))) →
        ∀ εS : ℝ, 0 < εS → εS ≤ min 1 (c0 * εd / nkR G k R) →
        ∃ P : Protocol m (CoeffArray m), P.Uses (fun s => PairBlockSetting s ∧
          BlocksWithin {W | ∃ S, IsRegion G k R S ∧ W = Wblock X S} s) ∧
          P.TimesIn (4 * k * abar)⁻¹ ∧ P.TotalTimeLE (P.N * (4 * k * abar)⁻¹) ∧
          (P.N : ℝ) ≤ C * K * abar ^ 2 * (m : ℝ) ^ 2 * (Vball G R : ℝ) ^ (4 * (k - 1)) / εd ^ 2 *
            Real.log (2 * nkR G k R / δ) *
            (1 + Real.log (1 + m * Vball G R * abar / εd)) ^ C ∧
          (∀ fit : CoeffArray m → SDPPoint m,
            (∀ xt, (fit xt).Feasible (candGeo G k R) ∧
              sdpObj k (candGeo G k R) xt (fit xt) ≤ sdpOpt k (candGeo G k R) xt + εS) →
            ∀ D : Decomp m, IsWitness k D → ExpTail G D abar μ →
              1 - δ ≤ succProb (P.mapOut (fun xt => (fit xt).gen (candGeo G k R))) (gen D)
                (fun Lh => InLgeo G k R Lh ∧ diamond (Lh - gen D) ≤ εd)) ∧
          ∃ stream : P.Record → DerivEst m,
            (∀ ρ, P.output ρ = truncInvert G k R (stream ρ)) ∧
            SLPComputes (encRecord P) decDeriv (DerivAgree G k R) stream
              (C * nkR G k R * P.N * (1 + Real.log (1 + m * Vball G R * abar / εd)) ^ C) ∧
            SLPComputes encDeriv decCoeff (CoeffClose k 0) (truncInvert G k R)
              (C * nkR G k R)) ∧
      ((2 * (Finset.univ.filter (fun e : Finset (Fin m) => candGeo G k R e)).card : ℕ) : ℝ) ≤
        C * nkR G k R ∧
      ∀ e : Finset (Fin m), candGeo G k R e → ∀ p : ℕ, (Iep e p).card ≤ 4 ^ k) ∧
    ∃ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) (R : ℕ) (d : RatSDPData m),
        d.cand = Finset.univ.filter (fun e => candGeo G k R e) → 0 < d.eps → d.eps ≤ 1 →
        0 < d.abar →
        ∀ (τ : ℝ) (D : Decomp m), IsWitness k D → StrengthLE D d.abar →
          (∀ e, D.term e ≠ 0 → candGeo G k R e) →
          sdpObj k (candGeo G k R) d.xt (pointOf D) ≤ τ →
          ∃ pt : RatPoint m, f (encInst k d) = encPoint k d.cand pt ∧
            pt.toPoint.Feasible (candGeo G k R) ∧
            sdpObj k (candGeo G k R) d.xt pt.toPoint ≤ τ + d.eps := by sorry

end FermiLindbladLearn
