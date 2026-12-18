-- Prove2me | Theorems.hex_d3.hex_b9.Thm_DeFinettiAnyDist_theorem_1
-- name    : DeFinettiAnyDist.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:01.339119+00:00
-- url     : https://prove2.me/theorems/d3b98cc0-271a-548d-a081-9f3a64d86d57
-- title:
--   Theorem 1 — quantum de Finetti representation for states as an operator inequality (exponential, standard, classical and pure clauses)
-- statement:
--   **Theorem 1 (Quantum de Finetti representation for states).** Fix $0\le r\le k\le n$, and let $\rho^{(n)}\in\mathcal D(\mathcal H^{\otimes n})$ be permutation invariant, $\dim\mathcal H=d\ge1$. Then:
--
--   1. There exist a probability measure $\mu_{nkr}$ on $\mathcal D(\mathcal H)$ and states $\omega^{(k,r)}_\sigma\in\mathcal D(\mathcal H^{\otimes k})$ that are $\binom kr$-almost-iid along $\sigma$ (Definition 1), such that
--   $$(1-\varepsilon_{nkr})\operatorname{Tr}_{n-k}\rho^{(n)}\le\int\omega^{(k,r)}_\sigma\,d\mu_{nkr}(\sigma),\qquad\varepsilon_{nkr}\le(n-k+1)^{d^2-1}\exp\Big(-\frac{(n-k)(r+1)}n\Big).\qquad(3),(4)$$
--   2. For $r=0$ there are $\mu_{nk0}$ and $\varepsilon_{nk0}$ with $(1-\varepsilon_{nk0})\operatorname{Tr}_{n-k}\rho^{(n)}\le\int\sigma^{\otimes k}\,d\mu_{nk0}(\sigma)$ and $\varepsilon_{nk0}\le d^2k/n$ (5). The same $\varepsilon_{nk0}$ also satisfies (4) at $r=0$.
--   3. If $\rho^{(n)}$ is classical (diagonal in the product basis), then 2 holds with $d$ in place of $d^2$ and with $\mu$ supported on classical (diagonal) states.
--   4. If $\rho^{(n)}$ is pure, then 2 holds with $d$ in place of $d^2$ and with $\mu$ supported on pure states.
--
--   Here $\operatorname{Tr}_{n-k}$ traces out the last $n-k$ systems, and $X\le Y$ is the Loewner order.
--
--   Differences from the source:
--   - reading: Definition 1 is stated for k ≥ 1 while the result allows k = 0 → `IsAlmostIID` applied at k = 0: the unique zero-site state is almost-iid; reason: boundary convention: the result is stated for 0 ≤ r ≤ k; at k = 0 the only state on the zero-site system is the scalar 1, which `IsAlmostIID` accepts (take ρ_ext = 1, any purification)
--   - reading: 'classical (i.e. diagonal in a product basis)' → diagonal in the fixed computational product basis |x_1⋯x_n⟩; μ supported on states diagonal in that basis; reason: the proof (p. 18) writes ρ^(n) = Σ_x p_x |x⟩⟨x| and dephases 'in this basis', one fixed basis of ℋ at every site
--   - reading: 'if ρ^(n) is … pure' (the proof applies Corollary 1 to a symmetric pure state) → every permutation-invariant pure ρ^(n), with no symmetric-subspace hypothesis; reason: a permutation-invariant pure state is symmetric or (for 2 ≤ n ≤ d) antisymmetric; in the antisymmetric case k ≥ 1 gives dk/n ≥ 1, so the clause holds trivially
--   - reading: the symbol ε_{nk0} in (5) is the ε_{nkr} of (3)-(4) at r = 0 → clause 2 asks for one ε satisfying both ε ≤ d²k/n and (4) at r = 0; reason: the paper uses one symbol; the r = 0 error 1 − p_0 = 1 − d_{n−k}/d_n is at most Dk/n, so one ε satisfies both
--   - reading: 'if ρ^(n) is classical … or pure, then d² can be replaced by d' → clauses 3 and 4 replace d² by d in the bound ε_{nk0} ≤ d²k/n of (5), giving ε ≤ dk/n; reason: the sentence follows (5) and is introduced by 'In this case' (r = 0, p. 4), and the proof (p. 18) obtains exactly this bound from Corollary 1 with D = d; the exponential bound (4) is not restated for these clauses
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
--   - encoding: operator-valued integrals ∫ X dμ (Bochner) → entrywise integrals `matInt` together with entrywise integrability `MatIntegrable` in the conclusion; reason: in a finite-dimensional matrix space the Bochner integral is computed entrywise; asserting integrability excludes the junk value 0 of a non-integrable integral
--   - encoding: ε with (1 − ε)X ≤ Y and ε ≤ bound → ∃ ε, ε ≤ bound ∧ (Y − (1 − ε)X) positive semidefinite; reason: the operator order X ≤ Y is positive semidefiniteness of Y − X; ε is existentially quantified with the printed bound
--   - encoding: probability measure on 𝒟(ℋ), ℋ of dimension d → a probability measure on the subtype of density matrices of `Fin d`, with the entrywise Borel structure, d ≥ 1; reason: standing assumption (finite-dimensional nonzero ℋ)
--   - encoding: the bounds (4) and (5) at n = 0 → real division with Lean's x/0 = 0; reason: n = 0 forces k = r = 0, where (4) reads 1 and (5) reads 0 in Lean, and both inequalities hold with ε = 0 since Tr_0 ρ^(0) = 1 = ∫ σ^⊗0 dμ
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Theorem 1, p. 3

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Theorem 1** (Quantum de Finetti representation for states; arXiv:2609.40343v1, Theorem 1,
pp. 3-4). Fix `0 ≤ r ≤ k ≤ n` and let `ρ^{(n)} ∈ 𝒟(ℋ^{⊗n})` be permutation invariant,
`dim ℋ = d ≥ 1`; `Tr_{n-k}` traces out the last `n - k` sites.
1. (3)-(4): there are a probability measure `μ_{nkr}` on `𝒟(ℋ)` and states `ω^{(k,r)}_σ`,
   `(k r)`-almost-iid along `σ`, with `(1 - ε_{nkr}) Tr_{n-k} ρ^{(n)} ≤ ∫ ω^{(k,r)}_σ dμ_{nkr}(σ)`
   for some `ε_{nkr} ≤ (n - k + 1)^{d²-1} exp(-(n-k)(r+1)/n)`.
2. (5), `r = 0`: there are `μ_{nk0}` and `ε_{nk0}` with
   `(1 - ε_{nk0}) Tr_{n-k} ρ^{(n)} ≤ ∫ σ^{⊗k} dμ_{nk0}(σ)`, `ε_{nk0} ≤ d²k/n` (and (4) at `r = 0`).
3. If `ρ^{(n)}` is classical (diagonal in the fixed product basis), (5) holds with `d` in place of
   `d²` and `μ` supported on classical (diagonal) states.
4. If `ρ^{(n)}` is pure, (5) holds with `d` in place of `d²` and `μ` supported on pure states. -/
theorem theorem_1 (d n k r : ℕ) (hd : 1 ≤ d) (hrk : r ≤ k) (hkn : k ≤ n)
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (hρ : IsState ρ) (hperm : IsPermInvariant ρ) :
    (∃ (μ : Measure (State (Fin d))) (ω : State (Fin d) → Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ)
        (ε : ℝ),
        IsProbabilityMeasure μ ∧ (∀ σ : State (Fin d), IsAlmostIID k r σ.1 (ω σ)) ∧
        MatIntegrable μ ω ∧ ε ≤ expBound (d ^ 2) n k r ∧
        (matInt μ ω - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef) ∧
    (∃ (μ : Measure (State (Fin d))) (ε : ℝ),
        IsProbabilityMeasure μ ∧ MatIntegrable μ (fun σ => tpow k σ.1) ∧
        ε ≤ ((d : ℝ) ^ 2 * k) / n ∧ ε ≤ expBound (d ^ 2) n k 0 ∧
        (matInt μ (fun σ => tpow k σ.1) - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef) ∧
    ((∀ x y, x ≠ y → ρ x y = 0) →
      ∃ (μ : Measure (State (Fin d))) (ε : ℝ),
        IsProbabilityMeasure μ ∧ (∀ᵐ σ ∂μ, ∀ a b, a ≠ b → σ.1 a b = 0) ∧
        MatIntegrable μ (fun σ => tpow k σ.1) ∧ ε ≤ ((d : ℝ) * k) / n ∧
        (matInt μ (fun σ => tpow k σ.1) - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef) ∧
    ((∃ ψ : (Fin n → Fin d) → ℂ, IsUnitVec ψ ∧ ρ = proj ψ) →
      ∃ (μ : Measure (State (Fin d))) (ε : ℝ),
        IsProbabilityMeasure μ ∧ (∀ᵐ σ ∂μ, ∃ v : Fin d → ℂ, IsUnitVec v ∧ σ.1 = proj v) ∧
        MatIntegrable μ (fun σ => tpow k σ.1) ∧ ε ≤ ((d : ℝ) * k) / n ∧
        (matInt μ (fun σ => tpow k σ.1) - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn ρ).PosSemidef) := by sorry

end DeFinettiAnyDist
