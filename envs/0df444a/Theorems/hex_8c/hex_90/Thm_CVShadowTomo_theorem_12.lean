-- Prove2me | Theorems.hex_8c.hex_90.Thm_CVShadowTomo_theorem_12
-- name    : CVShadowTomo.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:34.668203+00:00
-- url     : https://prove2.me/theorems/8c90d5d3-99fa-53b8-9f65-e800d8ee2cf2
-- title:
--   Theorem 12 — entropy estimation from homodyne shadows: tail bound over regions $|A|\le r$ (corrected: $M$ as large as the proof requires; factor $\tfrac12$ in the estimator (84))
-- statement:
--   Entropy estimation from homodyne shadows. Let $\rho$ be a state of $m\ge1$ modes with locally finite energy $\operatorname{Tr}((I+N^{(j)})\rho_j)\le E<\infty$ for every mode $j$, let $r\le m$, $\epsilon>0$, and let $M\in\mathbb N$ satisfy $1+M>4r^2E^2$, $\gamma\le\frac{rE}{1+rE}$ and $h(\gamma)+rE\,h(\gamma/(rE))+2r\ln(M+1)\gamma<\epsilon/3$, where $2\gamma=\frac{4rE}{(1+M)^{1/2}-2rE}$ and $h$ is the binary entropy (natural logarithm). With $\sigma_A^{(N)}(M)$ the homodyne shadow average of Theorem 9 over $N$ independent rounds, $S(\rho_A)=-\operatorname{Tr}\rho_A\ln\rho_A$ and $d=\lceil3(M+1)^r/\epsilon\rceil$,
--   $$\mathbb P\Big(\exists A,|A|\le r:\big|S(\rho_A)-H^{(d)}(\sigma_A^{(N)}(M))\big|\ge\epsilon\Big)\le2[m(M+1)]^r\exp\Big(-\frac{3N\epsilon'^2(M+1)^{-2r}}{6\Sigma_r^{(0)}(M)^2+2(\Sigma_r^{(0)}(M)+1)\epsilon'}\Big),$$
--   where $\epsilon'=\frac{\epsilon^2}{12(M+1)^re}2^{-4(M+1)^r/\epsilon}$ and $\Sigma_r^{(0)}(M)$ is (85) at $\alpha=0$.
--
--   Differences from the source:
--   - correction: “for any ε > 0 and M ∈ ℕ” → for every ε > 0 and every M ∈ ℕ with 1 + M > 4r²E², γ ≤ rE/(1+rE) and h(γ) + rE h(γ/(rE)) + 2r ln(M+1)γ < ε/3, where 2γ = 4rE/((1+M)^{1/2} − 2rE); reason: these are exactly the conditions the proof uses (p. 17: “assuming 1 + M > 4r²E²”, (107) for γ ∈ [0, rE/(1+rE)]; p. 18: “choosing M so that the first three terms are smaller than ε/3”). The printed statement is false: m = r = 1, M = 0, ε = 1, ρ = τ_ν with S(τ_ν) ≥ 40 (finite energy 1 + ν); every single-round estimate satisfies |ρ̂_0(0)_{00}| ≤ 4, so |H^{(3)}(σ)| ≤ 5 + 25/2 + 125/6 < 39 and the event has probability 1 for every N, while the right side is < 1 for N large (DISPROOF.md). Excluded cases: the M (for given r, E, ε) violating one of the three conditions, including every M ≤ 4r²E² − 1
--   - correction: ρ̂_j(M)_{n1,n2} = ∫ dy |y| e^{−i(y,0)S_j^{−⊺}ΩS_jx_j} χ_{|n2⟩⟨n1|}(S_j(y,0)^⊺) (84)/(93), y over ℝ → ½ ∫_ℝ dy |y| e^{−iyq_j} χ_{|n2⟩⟨n1|}(S_j(y,0)^⊺), the printed integrand and range with the factor ½ (`homEntry`); reason: the paper asserts E[ρ̂_A(M)] = 𝒫_M(ρ_A) (p. 14, after (93); from Lemma 6). With θ_j uniform on [−π, π] (density 1/(2π)) the pair (θ, y) ↦ y(cos θ, sin θ) covers ℝ² twice when y ranges over ℝ, so the printed (84) has E[ρ̂_j(M)_{n1,n2}] = 2⟨n1|ρ_j|n2⟩ and σ_A^{(N)}(M) → 2^{|A|}𝒫_M(ρ_A): the printed statement fails (e.g. ρ = |0⟩⟨0|, |A| = 1: σ → 2|0⟩⟨0| for every M, error → 1). The factor 2 enters through the distributional limit χ_ρ̂j(u_j) → 2π‖u_j‖δ((S_ju_j)_2)e^{…} (p. 14): the identity ∫dθ/(2π) e^{−½‖T_sR_θu‖²}/f_{μ,T}(u) = 1 (definition (55)) forces the weight π‖u‖δ, and the paper prints √2π‖u‖δ for the same limit on p. 4. With the factor ½ the polar integral covers ℝ² once in effect, Plancherel (34) gives E = ⟨n1|ρ_A|n2⟩ exactly, and the estimator matrix is Hermitian. Excluded cases: none (only the normalisation of the estimator changes)
--   - reading: homodyne round: θ_j uniform on [−π, π], rotation U_S, “homodyne measurement along the position axis”, defined only as the s → ∞ limit of the Gaussian protocol with T_s = diag(e^{−s}, e^{s}) (pp. 12-14); the estimator reads the outcome through the phase e^{−i(y,0)S_j^{−⊺}ΩS_jx_j} (84) → θ ~ `angleLaw` (independent uniform on [−π, π]); the outcome q ∈ ℝ^m has the law κ θ of the commuting quadratures Q_j with e^{−iyQ_j} = D(−y S_j(1,0)^⊺), characterized by E[e^{iΣ_j t_j q_j}] = χ_ρ(Σ_j t_j S_j(1,0)^⊺) for all t (`IsHomodyneKernel`, κ a Markov kernel); the phase of (84) is e^{−i y q_j}; reason: the paper gives no finite-s outcome model in the limit; this is the quadrature that the phase of (84) reads off, with the same rotation S_j that (84) applies to (y,0); by Lévy’s theorem the condition determines κ θ, and with it E[ρ̂_A(M)] = 𝒫_M(ρ_A), as the paper asserts after (93)
--   - reading: “locally finite energy Tr((I + N^{(j)})ρ_j) =: E < ∞” (p. 16) → `moment (reduce {j} ρ) 1 ≤ E` for every mode j; reason: E is a common finite bound on the single-mode energies, which is how the proof uses it (rE)
--   - encoding: S(ρ_A) = −Tr ρ_A ln ρ_A → the published extendedEntropyNats (in [0, ∞], nats), taken as a real number; reason: finite energy makes S(ρ_A) finite, so the real value is the entropy
--   - reading: |S(ρ_A) − H^{(d)}(σ_A^{(N)}(M))|, σ_A^{(N)}(M) a complex matrix → complex modulus of S(ρ_A) − H^{(d)}(σ), H^{(d)} computed with complex traces on the (M+1)^{|A|}-dimensional truncated space (P_M its identity); reason: the homodyne average is a complex (Hermitian) matrix, so H^{(d)} is computed with complex traces, which are real here; the modulus is the paper’s |·|
--   - encoding: an m-mode system (m implicit, ≥ 1) → hypothesis 1 ≤ m; reason: for m = 0 the factor log(2[m(M+1)]^r/δ) is log 0, undefined; the hypothesis only excludes this undefined case
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Theorem 12, p. 17

import Mathlib
import Definitions.hex_ca.hex_2d.Def_CVShadowTomo_Estimators

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

/-- Theorem 12 (arXiv:2211.07578v2, p. 17; corrected: `M` satisfies the three conditions the proof
uses, pp. 17-18; the homodyne estimator (84) carries the factor `½` as in Theorem 9). Entropy
estimation from homodyne shadows. Let `ρ` be a state of `m ≥ 1` modes with locally finite energy
`Tr((I + N^{(j)})ρ_j) ≤ E < ∞` for every mode `j`, `r ≤ m`, `ε > 0`, and `M ∈ ℕ` with
`1 + M > 4r²E²`, `γ ≤ rE/(1+rE)` and `h(γ) + rE h(γ/(rE)) + 2r ln(M+1) γ < ε/3`, where
`2γ = 4rE/((1+M)^{1/2} − 2rE)` and `h` is the binary entropy (nats). Then for every `N`,
with `σ_A^{(N)}(M)` the homodyne shadow average of `N` independent rounds,
`ℙ(∃A, |A| ≤ r : |S(ρ_A) − H^{(⌈3(M+1)^r/ε⌉)}(σ_A^{(N)}(M))| ≥ ε)
  ≤ 2[m(M+1)]^r exp(−3Nε′²(M+1)^{−2r}/(6Σ_r^{(0)}(M)² + 2(Σ_r^{(0)}(M)+1)ε′))`,
`ε′ = (ε²/(12(M+1)^r e)) 2^{−4(M+1)^r/ε}`. -/
theorem theorem_12 {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (hr : r ≤ m) (ρ : State (Occ (Fin m)))
    (κ : Kernel (Fin m → ℝ) (Fin m → ℝ)) [IsMarkovKernel κ]
    (hκ : IsHomodyneKernel ρ.coefficients κ)
    (E : ℝ) (hE : ∀ j : Fin m, moment (reduce {j} ρ.coefficients) 1 ≤ ENNReal.ofReal E)
    (ε : ℝ) (hε : 0 < ε) (M : ℕ)
    (hM1 : 4 * (r : ℝ) ^ 2 * E ^ 2 < 1 + M)
    (hM2 : 2 * r * E / (Real.sqrt (1 + M) - 2 * r * E) ≤ r * E / (1 + r * E))
    (hM3 : Real.binEntropy (2 * r * E / (Real.sqrt (1 + M) - 2 * r * E)) +
        r * E * Real.binEntropy (2 * r * E / (Real.sqrt (1 + M) - 2 * r * E) / (r * E)) +
        2 * r * Real.log (M + 1) * (2 * r * E / (Real.sqrt (1 + M) - 2 * r * E)) < ε / 3)
    (N : ℕ) :
    Measure.pi (fun _ : Fin N => homodyneLaw κ)
        {ω | ∃ A : Finset (Fin m), A.card ≤ r ∧
          ε ≤ ‖(((entropy (reduce A ρ.coefficients)).toReal : ℝ) : ℂ) -
            hPoly (Nat.ceil (3 * ((M : ℝ) + 1) ^ r / ε)) (empAvg (homEst M A) ω)‖} ≤
      ENNReal.ofReal (2 * ((m : ℝ) * ((M : ℝ) + 1)) ^ r *
        Real.exp (-(3 * N * epsPrime ε M r ^ 2 * ((M : ℝ) + 1) ^ (-(2 * (r : ℝ)))) /
          (6 * sigmaHom 0 r M ^ 2 + 2 * (sigmaHom 0 r M + 1) * epsPrime ε M r))) := by sorry

end CVShadowTomo
