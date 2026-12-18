-- Prove2me | Theorems.hex_7a.hex_28.Thm_DeFinettiAnyDist_theorem_4
-- name    : DeFinettiAnyDist.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:57.667432+00:00
-- url     : https://prove2.me/theorems/7a282884-85d9-5daa-840e-05814d80b9d9
-- title:
--   Theorem 4 — pure symmetric-state exponential de Finetti with the exact error $\varepsilon_{nkr}=\sum_{j>r}p_j$
-- statement:
--   **Theorem 4.** Fix integers $0\le r\le k\le n$, and let $|\Psi^{(n)}\rangle\in\operatorname{Sym}^n(\mathcal H)$ be a symmetric pure state, $\dim\mathcal H=D$. With $\{p_j\}_{j=0,\dots,k}$ defined in (35), let $\varepsilon_{nkr}:=\sum_{j=r+1}^kp_j$, with the convention $\varepsilon_{nkk}=0$. Then there exist a probability measure $\mu_{nkr}$ on the set of pure states in $\mathcal H$, and states $\omega^{(k,r)}_\phi$ that are $\binom kr$-almost-iid along $|\phi\rangle\in\mathcal H$, such that
--   $$(1-\varepsilon_{nkr})\Psi^{(k)}\le\int\omega^{(k,r)}_\phi\,d\mu_{nkr}(\phi).\qquad(40)$$
--   Moreover,
--   $$\varepsilon_{nkr}\le(n-k+1)^{D-1}\exp\Big(-\frac{(n-k)(r+1)}n\Big).\qquad(41)$$
--   Here $\Psi^{(k)}=\operatorname{Tr}_{n-k}|\Psi^{(n)}\rangle\langle\Psi^{(n)}|$ (the last $n-k$ systems traced out).
--
--   Differences from the source:
--   - reading: Definition 1 is stated for k ≥ 1 while the result allows k = 0 → `IsAlmostIID` applied at k = 0: the unique zero-site state is almost-iid; reason: boundary convention: the result is stated for 0 ≤ r ≤ k; at k = 0 the only state on the zero-site system is the scalar 1, which `IsAlmostIID` accepts (take ρ_ext = 1, any purification)
--   - encoding: ℋ a finite-dimensional Hilbert space → ℋ = α → ℂ for a nonempty finite index type α (D = card α ≥ 1); reason: standing assumption of Section 3 (p. 10); a Hilbert space carrying states is nonzero
--   - encoding: a probability measure on the set of pure states of ℋ → a probability measure on ℂ^D concentrated on unit vectors (`IsPureStateMeasure`); reason: a pure state is represented by a unit vector; every integrand depends only on |φ⟩⟨φ|
--   - encoding: Tr_{n−k} traces out n − k of the n systems → `ptraceLast` traces out the last n − k sites; reason: the paper fixes positions k+1, …, n in (58)-(59); under permutation invariance the choice does not matter
--   - encoding: operator-valued integrals ∫ X dμ (Bochner) → entrywise integrals `matInt` together with entrywise integrability `MatIntegrable` in the conclusion; reason: in a finite-dimensional matrix space the Bochner integral is computed entrywise; asserting integrability excludes the junk value 0 of a non-integrable integral
--   - encoding: (41) at n = 0 → real division with Lean's x/0 = 0 in the exponent; reason: n = 0 forces k = r = 0, where ε = 0 and the bound is 1 in both readings
-- source:
--   Ye, Bergh, Datta, Quantum de Finetti theorems for states and channels in any distance measure, arXiv:2609.40343v1, Theorem 4, p. 15

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace DeFinettiAnyDist

/-- **Theorem 4** (arXiv:2609.40343v1, Theorem 4, pp. 15-16). Fix integers `0 ≤ r ≤ k ≤ n` and
let `|Ψ^{(n)}⟩ ∈ Sym^n(ℋ)` be a symmetric pure state, `dim ℋ = D ≥ 1`. With `p_j` of (35) let
`ε_{nkr} = Σ_{j=r+1}^{k} p_j` (`ε_{nkk} = 0`). Then there exist a probability measure `μ_{nkr}`
on pure states of `ℋ` and states `ω^{(k,r)}_φ`, `(k r)`-almost-iid along `|φ⟩`, with
`(1 - ε_{nkr}) Ψ^{(k)} ≤ ∫ ω^{(k,r)}_φ dμ_{nkr}(φ)` (40); moreover
`ε_{nkr} ≤ (n - k + 1)^{D-1} exp(-(n-k)(r+1)/n)` (41). -/
theorem theorem_4 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (n k r : ℕ) (hrk : r ≤ k) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ)
    (hsym : IsSymVec Ψ) :
    (∃ (μ : Measure (α → ℂ)) (ω : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ),
        IsPureStateMeasure μ ∧
        (∀ φ, IsUnitVec φ → IsAlmostIID k r (proj φ) (ω φ)) ∧
        MatIntegrable μ ω ∧
        (matInt μ ω -
          ((1 - epsPure (Fintype.card α) n k r : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)).PosSemidef) ∧
      epsPure (Fintype.card α) n k r ≤ expBound (Fintype.card α) n k r := by sorry

end DeFinettiAnyDist
