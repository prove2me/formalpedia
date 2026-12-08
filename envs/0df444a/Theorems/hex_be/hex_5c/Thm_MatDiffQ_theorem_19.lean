-- Prove2me | Theorems.hex_be.hex_5c.Thm_MatDiffQ_theorem_19
-- name    : MatDiffQ.theorem_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:43.973469+00:00
-- url     : https://prove2.me/theorems/be5c4b75-3e04-5da0-9385-d39249392172
-- title:
--   Theorem 19 — time-dependent LCHS history-state preparation; N_ξA bound
-- statement:
--   (i) There is a universal $C_1$ such that for $\|A(s)\|\le a$ and $\mathrm{lognorm}(A(s))\le\xi_A(s)$ on $[0,t]$ ($\xi_A$ integrable), $a,t>0$, $M=\lceil ta\rceil$, $R\ge1$: $N_{\xi A}=\sum_{m<R}e^{2\int_0^t\xi_A}+\sum_{m=R}^{M+R-1}e^{2\int_{t_{m+1-R}}^t\xi_A}\le C_1(Re^{2\int_0^t\xi_A}+a\int_0^tds\,e^{2\int_s^t\xi_A})$. (ii) There are universal $C_0,\kappa$ such that for all $n,\mathrm{nanc}$, $a,t>0$, $R\ge1$, known integrable $\xi_A$, $\epsilon_{\rm hist}>0$ and known $\Gamma\ge0$ there are a time grid $J=2^r$ and a circuit with at most one query to $U_x$, at most $C_0\max\{1,ta\ell(1/\epsilon_{\rm hist})\ell(ta\ell(1/\epsilon_{\rm hist})/\epsilon_{\rm hist})\}$ queries to (controlled) $U_A$ and inverse and at most $C_0(ta+R)(\ell(ta)+\ell(1/\epsilon_{\rm hist})+\ell(g_t\Gamma))^\kappa(1+\mathrm{nanc})$ additional gates, such that for every $C^1$ coefficient $A$ as above with $\|A'(s)\|\le\Gamma$, every block-encoding of $\sum_j|j\rangle\langle j|\otimes A(\tau_j)/a$ and every $U_x|0\rangle=|x_{\rm in}\rangle$ the output is within $\epsilon_{\rm hist}$ of $|0\rangle_fN_{\xi A}^{-1/2}(\sum_{m<R}|m\rangle W_A(t,0)|x_{\rm in}\rangle+\sum_{m=R}^{R+M-1}|m\rangle W_A(t,t_{m+1-R})|x_{\rm in}\rangle)+|0^\perp\rangle$.
--
--   Differences from the source:
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: O(ta log(1/ϵ_hist) log(ta log(1/ϵ_hist)/ϵ_hist) (queries)) → C₀ · max{1, ta log(1/ϵ_hist) log(ta log(1/ϵ_hist)/ϵ_hist) (queries)}; reason: R13: O-notation is about large values; one query is unavoidable when the bound falls below 1
--   - reading: gate counts that ignore the number of block-encoding ancilla qubits ('we will ignore the dependence on a', p. 17) → the gate bound carries a factor (1 + nanc); reason: R8b: the dropped ancilla dependence is at most linear (reflections on the ancilla register)
--   - reading: a time register of J grid points, J polynomial in t, 1/ϵ and the derivative bound → J = 2^r with r chosen by the circuit (existential before the instance), τ_j = j t / J; reason: R9: the grid is part of the algorithm
--   - reading: a ≥ ‖A(t)‖ (> 0) for time-dependent A → ‖A(s)‖ ≤ a for every s ∈ [0,t], with a > 0; reason: R10: the bound is uniform on [0,t]
--   - generalization: a ≥ ‖A(t)‖ > 0 → ‖A(s)‖ ≤ a on [0,t] with a > 0; A = 0 allowed; reason: the construction does not use ‖A‖ > 0
--   - encoding: ξ_A(s) 'a known function' → an interval-integrable function on [0,t]; reason: makes ∫ξ_A meaningful
--   - encoding: A′(s) appears in the bounds (A differentiable on [0,t]) → A is C¹ on [0,t] (entrywise), with derivative bound Γ (`TDCoeff`); reason: the standing assumption of Appendix B, p. 29
--   - encoding: W_A(t,s) = T̃ e^{∫_s^t A} (anti-time-ordered exponential, (B6), (B8)) → any family W with W(s,s) = 1 and ∂_t W(t,s) = W(t,s) A(t) on [0,T]² (`IsTransition`); reason: the ODE (B6) has exactly one solution for continuous A; quantifying over it is the same object
--   - encoding: U|0⟩_a|0⟩_clock|0⟩_hist ≈ (target) + |0⊥⟩, with |0⊥⟩ orthogonal to |0⟩_a → the component of U|0⟩ on which all flag/work wires are 0 is within ϵ of the target (`PrepWithin`); reason: the best |0⊥⟩ is the flag-≠0 component of U|0⟩, so the two conditions are equivalent
--   - encoding: the clock register |m⟩ (log₂(M+R) qubits) → ⌈log₂(M+R)⌉ qubits holding m in binary; prepared states must vanish on clock values ≥ M+R, block-encoded clock operators are compared on clock values < M+R (`PrepWithin`, `IsClockBlockEncoding`); reason: the paper's states and operators live on the M+R clock values
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
--   - encoding: 'using 1 query to U_x' → at most one query to U_x; reason: an upper bound on resources
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Theorem 19, p. 38

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit
import Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep

open scoped Matrix

namespace MatDiffQ

/-- **Theorem 19** (History state preparation via LCHS (time-dependent); arXiv:2605.16195v1,
p. 38). Let `max_s ‖A(s)‖ ≤ a`, `a > 0`, `t > 0`, `M = ⌈ta⌉`, `R ≥ 1`, and `ξ_A(s)` a known
(integrable) function upper bounding the log-norm of `A(s)` on `[0,t]`.
(i) (B72) `N_{ξA} = ∑_{m<R} e^{2∫₀ᵗ ξ_A} + ∑_{m=R}^{M+R−1} e^{2∫_{t_{m+1−R}}^t ξ_A}
∈ O(R e^{2∫₀ᵗ ξ_A} + a ∫₀ᵗ ds e^{2∫_s^t ξ_A})`.
(ii) `U_hist^{(LCHS)}|0⟩_f|0⟩_clock|0⟩_hist = |0⟩_f N_{ξA}^{−1/2} (∑_{m<R} |m⟩ W_A(t,0)|x_in⟩ +
∑_{m=R}^{R+M−1} |m⟩ W_A(t,t_{m+1−R})|x_in⟩) + |0⊥⟩` can be implemented within `ϵ_hist`, with a
time grid `J = 2^r` of the circuit's choice, using 1 query to `U_x`,
`O(ta log(1/ϵ_hist) log(ta log(1/ϵ_hist)/ϵ_hist))` queries to controlled-`U_A` and its inverse,
and `O((ta + R) polylog(ta, 1/ϵ_hist, g_t max_s ‖A′(s)‖))` additional gates, `g_t = max{t/a, t²}`
(`Γ` a known derivative bound; polylog as `(∑ ℓ)^κ`; queries `≥ 1` allowed; gate count with the
factor `1 + nanc`). -/
theorem theorem_19 :
    (∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : ℝ → Matrix ι ι ℂ)
        (ξ : ℝ → ℝ) (a t : ℝ) (R : ℕ),
        0 < a → 0 < t → 1 ≤ R → IntervalIntegrable ξ MeasureTheory.volume 0 t →
        (∀ s ∈ Set.Icc 0 t, specNorm (A s) ≤ a) →
        (∀ s ∈ Set.Icc 0 t, LogNormLE (A s) (ξ s)) →
        normXiT ξ t ⌈t * a⌉₊ R ≤
          C₁ * (R * Real.exp (2 * ∫ τ in (0 : ℝ)..t, ξ τ) +
            a * ∫ s in (0 : ℝ)..t, Real.exp (2 * ∫ τ in s..t, ξ τ))) ∧
    (∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ (n nanc : ℕ) (a t : ℝ) (R : ℕ) (ξ : ℝ → ℝ) (ε Γ : ℝ),
        0 < a → 0 < t → 1 ≤ R → 0 < ε → 0 ≤ Γ →
        IntervalIntegrable ξ MeasureTheory.volume 0 t →
        ∃ (r f : ℕ) (gs : List (Gate Orc (widthT n r nanc)
            ((n + Nat.clog 2 (⌈t * a⌉₊ + R)) + f))),
          queries gs .phi ≤ 1 ∧ queries gs .B = 0 ∧ queries gs .C = 0 ∧ queries gs .D = 0 ∧
          queries gs .psi = 0 ∧
          (queries gs .A : ℝ) ≤
            C₀ * max 1 (t * a * ell (1 / ε) * ell (t * a * ell (1 / ε) / ε)) ∧
          (gateCount gs : ℝ) ≤
            C₀ * (t * a + R) * (ell (t * a) + ell (1 / ε) + ell (max (t / a) (t ^ 2) * Γ)) ^ κ *
              (1 + nanc) ∧
          ∀ (A : ℝ → Op n) (WA : ℝ → ℝ → Op n) (x : Bits n → ℂ)
            (O : ∀ j, Op (widthT n r nanc j)),
            TDCoeff A t a Γ → (∀ s ∈ Set.Icc 0 t, LogNormLE (A s) (ξ s)) →
            IsTransition A t WA →
            IsBlockEncoding (k := n + r) (a := nanc) a 0 (O .A) (timeDiag A t) →
            IsStatePrep (w := n) (O .phi) x →
            PrepWithin (runMat O gs)
              (fun q => ((Real.sqrt (normXiT ξ t ⌈t * a⌉₊ R))⁻¹ : ℂ) *
                histRev WA t ⌈t * a⌉₊ R x q) ε) := by sorry

end MatDiffQ
