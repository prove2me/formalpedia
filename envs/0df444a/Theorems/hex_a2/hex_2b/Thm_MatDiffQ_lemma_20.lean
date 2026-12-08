-- Prove2me | Theorems.hex_a2.hex_2b.Thm_MatDiffQ_lemma_20
-- name    : MatDiffQ.lemma_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:20.14958+00:00
-- url     : https://prove2.me/theorems/a22b003a-7b98-5ef3-9948-d9f4e9bde157
-- title:
--   Lemma 20 — time-dependent block-encoding of I_{C,D} with λ ≤ max{che², d/R} (corrected: + log(M+R) gates for the clock)
-- statement:
--   There is a universal $C_0$ such that for all $n,\mathrm{nanc}$, $a,b,c,d>0$, $t>0$, $\mu=\max\{a,b\}$, $M=\lceil\mu t\rceil$, $h=t/M$, $R\ge1$, $\epsilon_{\rm be}>0$ and known $\Gamma_A,\Gamma_B,\Gamma_C\ge0$ there are $\lambda\le\max\{che^2,d/R\}$, $K\ge1$ with $2K\le C_0\ell(\lambda/\epsilon_{\rm be})/\ell(\ell(\lambda/\epsilon_{\rm be}))$, a time grid $J=2^r$, an ancilla count $a_{IC,D}\le2K\mathrm{nanc}+C_0(\ell(\Gamma_A/(\mu^2\epsilon_{\rm be}))+\ell(\Gamma_B/(\mu^2\epsilon_{\rm be}))+\ell(c/(\mu\epsilon_{\rm be})+\Gamma_C/(\mu^2\epsilon_{\rm be})))$ and a circuit with $K$ queries to $U_A$, $K$ to $U_B$, one to $U_C$, one to $U_D$ and at most $C_0\big((K\mathrm{nanc}+\ell(\Gamma_A/(\mu^2\epsilon_{\rm be}))+\ell(\Gamma_B/(\mu^2\epsilon_{\rm be})))\frac{\ell(\lambda/\epsilon_{\rm be})}{\ell(\ell(\lambda/\epsilon_{\rm be}))}+\ell(\frac c{\mu\epsilon_{\rm be}}+\frac{\Gamma_C}{\mu^2\epsilon_{\rm be}})+\ell(M+R)\big)$ additional gates that, for every $C^1$ instance ($\|A(s)\|\le a$, $\|A'(s)\|\le\Gamma_A$, etc.) with block-encodings (B2)-(B5), is a $(\lambda,a_{IC,D},\epsilon_{\rm be})$-block-encoding of $I_{C,D}$ (B26) (on the clock values $<M+R$).
--
--   Differences from the source:
--   - correction: the gate count (B85) → the gate count (B85) plus an additive ℓ(M+R) (clock register); reason: P3: a circuit of g gates and q queries can depend on at most 2g + q·(width+1) wires; with identity oracles the target separates clock value 0 from the other values of an arbitrarily large clock register, so Ω(log(M+R)) gates are needed while the printed bound is constant (DISPROOF.md); the paper counts this cost in Lemma 7 (U_frac, O(log((M+R)/ϵ)))
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: a_{IC,D} = 2Ka + O(…) → a_{IC,D} ≤ 2K nanc + C₀(…); reason: R1, R8
--   - reading: D(τ)/d → 1 ⊗ D/d with D constant; reason: (B5): D is the constant initial condition
--   - reading: a time register of J grid points, J polynomial in t, 1/ϵ and the derivative bound → J = 2^r with r chosen by the circuit (existential before the instance), τ_j = j t / J; reason: R9: the grid is part of the algorithm
--   - reading: a ≥ ‖A(t)‖ (> 0) for time-dependent A → ‖A(s)‖ ≤ a for every s ∈ [0,t], with a > 0; reason: R10: the bound is uniform on [0,t]
--   - encoding: A′(s) appears in the bounds (A differentiable on [0,t]) → A is C¹ on [0,t] (entrywise), with derivative bound Γ (`TDCoeff`); reason: the standing assumption of Appendix B, p. 29
--   - encoding: W_A(t,s) = T̃ e^{∫_s^t A} (anti-time-ordered exponential, (B6), (B8)) → any family W with W(s,s) = 1 and ∂_t W(t,s) = W(t,s) A(t) on [0,T]² (`IsTransition`); reason: the ODE (B6) has exactly one solution for continuous A; quantifying over it is the same object
--   - encoding: the clock register |m⟩ (log₂(M+R) qubits) → ⌈log₂(M+R)⌉ qubits holding m in binary; prepared states must vanish on clock values ≥ M+R, block-encoded clock operators are compared on clock values < M+R (`PrepWithin`, `IsClockBlockEncoding`); reason: the paper's states and operators live on the M+R clock values
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 20, p. 39

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit
import Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 20** (Block-encoding `I_{C,D}` in the time-dependent setting; arXiv:2605.16195v1,
p. 39), **corrected: the gate count carries an additive `log(M+R)` for the clock register**.
There is a universal constant `C₀` such that: let `a, b, c, d > 0`, `t > 0`, `µ = max{a, b}`,
`M = ⌈µt⌉`, `h = t/M`, `R ≥ 1`, `ϵ_be > 0` and known derivative bounds
`Γ_A ≥ max_s ‖A′(s)‖`, `Γ_B ≥ max_s ‖B′(s)‖`, `Γ_C ≥ max_s ‖C′(s)‖`. There are
`λ ≤ max{che², d/R}`, `K` with `2K ≤ C₀ log(λ/ϵ_be)/log log(λ/ϵ_be)`, an ancilla count
`a_{IC,D} ≤ 2K nanc + C₀ (log(Γ_A/(µ²ϵ_be)) + log(Γ_B/(µ²ϵ_be)) + log(c/(µϵ_be) + Γ_C/(µ²ϵ_be)))`
and a circuit, with a time grid `J = 2^r` of its choice, using `K` queries to `U_A` (as `U_A†`),
`K` to `U_B`, one to `U_C`, one to `U_D` and
`O((K nanc + log(Γ_A/(µ²ϵ_be)) + log(Γ_B/(µ²ϵ_be))) log(λ/ϵ_be)/log log(λ/ϵ_be) +
log(c/(µϵ_be) + Γ_C/(µ²ϵ_be)) + log(M+R))` additional gates, which for every `C¹` instance
(`max_s ‖A(s)‖ ≤ a`, etc., `‖D‖ ≤ d`) with block-encodings (B2)-(B5) is a
`(λ, a_{IC,D}, ϵ_be)`-block-encoding of `I_{C,D}` (B26) (`log = ℓ`). -/
theorem lemma_20 :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n nanc : ℕ) (a b c d t : ℝ) (R : ℕ) (ε ΓA ΓB ΓC : ℝ),
        0 < a → 0 < b → 0 < c → 0 < d → 0 < t → 1 ≤ R → 0 < ε →
        0 ≤ ΓA → 0 ≤ ΓB → 0 ≤ ΓC →
        let μ := max a b
        let M := ⌈μ * t⌉₊
        let h := t / M
        ∃ (lam : ℝ) (K r aI : ℕ), lam ≤ max (c * h * Real.exp 2) (d / R) ∧ 1 ≤ K ∧
          (2 * K : ℝ) ≤ C₀ * ell (lam / ε) / ell (ell (lam / ε)) ∧
          (aI : ℝ) ≤ 2 * K * nanc +
            C₀ * (ell (ΓA / (μ ^ 2 * ε)) + ell (ΓB / (μ ^ 2 * ε)) +
              ell (c / (μ * ε) + ΓC / (μ ^ 2 * ε))) ∧
          ∃ gs : List (Gate Orc (widthT n r nanc) ((n + Nat.clog 2 (M + R)) + aI)),
            queries gs .A = K ∧ queries gs .B = K ∧ queries gs .C = 1 ∧ queries gs .D = 1 ∧
            queries gs .phi = 0 ∧ queries gs .psi = 0 ∧
            (gateCount gs : ℝ) ≤
              C₀ * ((K * nanc + ell (ΓA / (μ ^ 2 * ε)) + ell (ΓB / (μ ^ 2 * ε))) *
                  ell (lam / ε) / ell (ell (lam / ε)) +
                ell (c / (μ * ε) + ΓC / (μ ^ 2 * ε)) + ell (M + R)) ∧
            ∀ (A B C : ℝ → Op n) (D : Op n) (WA WB : ℝ → ℝ → Op n)
              (O : ∀ j, Op (widthT n r nanc j)),
              TDCoeff A t a ΓA → TDCoeff B t b ΓB → TDCoeff C t c ΓC →
              IsTransition A t WA → IsTransition B t WB →
              IsBlockEncoding (k := n + r) (a := nanc) a 0 (O .A) (timeDiag A t) →
              IsBlockEncoding (k := n + r) (a := nanc) b 0 (O .B) (timeDiag B t) →
              IsBlockEncoding (k := n + r) (a := nanc) c 0 (O .C) (timeDiag C t) →
              IsBlockEncoding (k := n + r) (a := nanc) d 0 (O .D) (idTensor D) →
              IsClockBlockEncoding lam ε (runMat O gs) (IbigT C D WA WB t M R) := by sorry

end MatDiffQ
