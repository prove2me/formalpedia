-- Prove2me | Theorems.hex_4a.hex_7f.Thm_QCloneFan_eq_300
-- name    : QCloneFan.eq_300
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:23:00.388486+00:00
-- url     : https://prove2.me/theorems/4a7f2932-597f-517e-bd95-1d9ee8656433
-- title:
--   Eqs. (300)-(301) — every N → M symmetric Gaussian cloner has σ² ≥ (M−N)/(MN), fidelity ≤ MN/(MN+M−N); attained
-- statement:
--   For `1 ≤ N ≤ M`: (i) every `N → M` symmetric Gaussian cloner of coherent states — a linear CPTP map from `N` modes to `M` modes (Stinespring isometry `V`) whose every single clone of `|α⟩^{⊗N}` is the mixture (298) with the same variance `σ² = s ≥ 0`, for every `α` — has `s ≥ σ̄²_{N,M} = (M−N)/(MN)` (300), and its cloning fidelity on every clone and every `|α⟩` is at most `MN/(MN + M − N)` (301); (ii) the bound is attained: some symmetric Gaussian cloner has `s = (M−N)/(MN)`.
--
--   Differences from the source:
--   - encoding: a linear completely positive (trace-preserving) map C_{N,M} : H^{⊗N} → H^{⊗M} → a Stinespring isometry V : ℓ²(ℕ^N) → ℓ²(ℕ × ℕ^M), the clones being the reductions of V|α⟩^{⊗N}; reason: every normal CPTP map between separable Fock spaces has a Stinespring dilation with a separable environment (basis ℕ)
--   - encoding: D(β)|α⟩⟨α|D(β)† → |α+β⟩⟨α+β| in Fock-basis entries; reason: the phase cancels
--   - reading: "the lower bound of σ_{N,M} is (M−N)/(MN), which implies the optimal fidelity MN/(MN+M−N)" → (i) every symmetric Gaussian cloner has s ≥ (M−N)/(MN) and fidelity ≤ MN/(MN+M−N); (ii) some cloner has s = (M−N)/(MN); reason: "lower bound" and "optimal" are tight: Sec. VIII.B-D constructs the attaining cloner
--   - generalization: σ² > 0 → s ≥ 0, s = 0 meaning perfect clones |α⟩⟨α|; reason: includes the limit; for N < M it is excluded by the bound, for N = M it is the identity
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. VIII.A, Eqs. (300)-(301) (Gaussian cloning bound), p. 67

import Mathlib
import Definitions.hex_fe.hex_26.Def_QCloneFan_Gaussian

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. VIII.A, Eqs. (300)-(301)** (arXiv:1301.2956v4, p. 67; Cerf and Iblisdir), the optimal
Gaussian cloning bound. For `1 ≤ N ≤ M`: (i) every `N → M` symmetric Gaussian cloner of coherent
states — a linear CPTP map from `N` modes to `M` modes (Stinespring isometry `V`) whose every
single clone of `|α⟩^{⊗N}` is the mixture (298) with the same variance `σ² = s ≥ 0`, for every `α` —
has `s ≥ σ̄²_{N,M} = (M−N)/(MN)` (300), and its cloning fidelity on every clone and every `|α⟩` is at
most `MN/(MN + M − N)` (301); (ii) the bound is attained: some symmetric Gaussian cloner has
`s = (M−N)/(MN)`. -/
theorem eq_300 (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    (∀ (s : ℝ) (V : Fock (Fin N → ℕ) →ₗᵢ[ℂ] Fock (ℕ × (Fin M → ℕ))),
      0 ≤ s → IsSymGaussCloner N M s V →
        ((M : ℝ) - N) / ((M : ℝ) * N) ≤ s ∧
        ∀ (α : ℂ) (ψ : Fock (Fin N → ℕ)), (∀ x, ψ x = ∏ i, cohCoeff α (x i)) → ∀ k : Fin M,
          (cloneFid (V ψ) k α).re ≤ ((M : ℝ) * N) / ((M : ℝ) * N + M - N)) ∧
    ∃ V : Fock (Fin N → ℕ) →ₗᵢ[ℂ] Fock (ℕ × (Fin M → ℕ)),
      IsSymGaussCloner N M (((M : ℝ) - N) / ((M : ℝ) * N)) V := by sorry

end QCloneFan
