-- Prove2me | Theorems.hex_c8.hex_bb.Thm_PurifMetrology_lemma_S3
-- name    : PurifMetrology.lemma_S3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:29:06.355623+00:00
-- url     : https://prove2.me/theorems/c8bbf1bf-fb39-5e67-a414-5c82813f58fd
-- title:
--   Lemma S3 (Identifiability and expressibility) — near $(\check\theta,\check U)$ the state $\psi_{\theta,U}$ has a unique $(C1)$ chart $\varphi$
-- statement:
--   Assume Appendix A (1)–(9) and fix a basis {H_i} of the traceless Hermitian r×r matrices. Let κ₄ > 0 be a constant of Lemma S2 (1), i.e. φ ↦ exp(−i Σ φ_i H_i) ∈ PU(r) is injective on {‖φ‖ ≤ κ₄}. For every κ ∈ (0, κ₄) there is η > 0 such that for all (θ, U), (θ̌, Ǔ) ∈ Θ̄ × PU(r) with 1 − |⟨ψ_θ,U|ψ_θ̌,Ǔ⟩|² < η there is a unique φ with (θ, φ) ∈ B_κ(ϕ̌) := {ϕ : ‖ϕ − ϕ̌‖ < κ}, ϕ̌ = (θ̌, 0), and ψ_θ,U = ψ_θ,φ as rays, where |ψ_θ,φ⟩ = Σ_j √λ_j,θ |e_j,θ⟩ ⊗ exp(−i Σ φ_i H_i) Ǔ|j⟩ is the (C1) parameterization built on Ǔ.
--
--   Differences from the source:
--   - reading: κ4 = the constant of Lemma S2 (1) → any κ₄ > 0 with the Lemma S2 (1) injectivity property (a hypothesis); reason: the proof uses κ₄ only through that property; Lemma S2 (1) supplies such a κ₄
--   - encoding: ψθ,U = ψθ,φ (states as rays in CP^{dr−1}) → PhaseEq (purU θ U) (purC Ǔ θ φ): equal up to a global phase; reason: Appendix C views states in CP^{dr−1}; unit vectors with the same ray differ by a phase
--   - encoding: Bκ(ϕ̌) = {ϕ | ‖ϕ − ϕ̌‖ < κ}, ϕ̌ = (θ̌, 0) → ‖joinParam θ φ − joinParam θ̌ 0‖ < κ in EuclideanSpace ℝ (Fin m ⊕ Fin (r²−1)); reason: the Euclidean norm of ℝ^{m+r²−1}
--   - reading: (9): ρθ "along with all regularity assumptions (except (1))" extends from Θ to Θ⋄ ⊇ Θ̄; (7), (8) uniform constants → AppendixA_Thm2: Θ open bounded; Θd open bounded with closure Θ ⊆ Θd; (2)–(6) and the uniform bounds (7) c ≤ λ_i and (8) a•1 ⪯ J(ρθ) ⪯ b•1 (a, b, c > 0) on Θd; reason: (9) says every regularity assumption except (1), so also (7) and (8), holds on Θ⋄; this is what makes the statements on Θ̄ meaningful
--   - encoding: U, Ǔ ∈ PU(r) = U(r)/U(1), d_PU(U, U0) = min_α ‖U − U0 e^{iα}‖ (‖·‖ = ‖·‖∞) → U : Matrix.unitaryGroup (Fin r) ℂ; dPU U U0 = ⨅ α : ℝ, ‖U − exp(iα) • U0‖ with the operator norm of toEuclideanCLM; equality in PU(r) = PhaseEq (equal up to a phase); reason: dPU and PhaseEq are invariant under phases, so they are functions on PU(r); the infimum over the circle is attained, so ⨅ is the min
--   - reading: ρθ ∈ ℝ^{d×d} (Appendix A (2)) → complex d×d density matrices ρ θ : Matrix (Fin d) (Fin d) ℂ with unit trace; reason: the paper treats ρθ as a quantum state with Hermitian (complex) operators throughout (Eqs. (4), (11)); the real case is included
--   - encoding: Appendix A (2) ρθ is C³ and (3) ρθ has rank r with distinct positive eigenvalues, (4) the C³ eigen-decomposition → SpectralOn: orthonormal e_i, ρ θ = Σ_i λ_i |e_i⟩⟨e_i|, λ_i > 0 for the r support indices (indices from 0: i < r), λ_i = 0 otherwise, distinct positive λ_i, λ_i and e_i C³ on the set; r ≤ d as a binder; reason: (2), the rank and positivity of (3) follow from (4) with C³ data and are not repeated; r ≤ d is implied by rank r and only types the support indices
-- source:
--   arXiv:2605.03975v3, Lemma S3, SM p. 3 (PDF 11)

import Mathlib
import Definitions.hex_ad.hex_ee.Def_PurifMetrology_Regularity
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace PurifMetrology

open Matrix

/-- **Lemma S3 (Identifiability and expressibility)** (arXiv:2605.03975v3, SM p. 3, PDF 11).
Under Appendix A (1)–(9), with a fixed basis `{H_i}` of traceless Hermitian operators and `κ₄` a
constant of Lemma S2 (1) (injectivity of `φ ↦ exp(−i Σ φ_i H_i)` in `PU(r)` on `‖φ‖ ≤ κ₄`): for
every `κ ∈ (0, κ₄)` there is `η > 0` such that for all `(θ, U), (θ̌, Ǔ) ∈ Θ̄ × PU(r)` with
`1 − |⟨ψ_{θ,U}|ψ_{θ̌,Ǔ}⟩|² < η` there is a unique `φ` with `(θ, φ) ∈ B_κ(ϕ̌)`, `ϕ̌ = (θ̌, 0)`, and
`ψ_{θ,U} = ψ_{θ,φ}` (rays; `ψ_{θ,φ}` the (C1) parameterization built on `Ǔ`). -/
theorem lemma_S3 {m d r : ℕ} (hrd : r ≤ d)
    (Θ Θd : Set (EuclideanSpace ℝ (Fin m)))
    (ρ : EuclideanSpace ℝ (Fin m) → Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (hA : AppendixA_Thm2 Θ Θd ρ r lam e)
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hH : IsTracelessHermitianBasis H) :
    ∀ κ₄ : ℝ, 0 < κ₄ →
      (∀ φ φ' : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
        ‖φ‖ ≤ κ₄ → ‖φ'‖ ≤ κ₄ → PhaseEq (expChart H φ) (expChart H φ') → φ = φ') →
      ∀ κ : ℝ, 0 < κ → κ < κ₄ → ∃ η : ℝ, 0 < η ∧
        ∀ θ ∈ closure Θ, ∀ θc ∈ closure Θ, ∀ U Uc : Matrix.unitaryGroup (Fin r) ℂ,
          infidelity (purU hrd lam e θ U) (purU hrd lam e θc Uc) < η →
            ∃! φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
              ‖joinParam θ φ - joinParam θc 0‖ < κ ∧
                PhaseEq (purU hrd lam e θ U) (purC hrd lam e H Uc θ φ) := by sorry

end PurifMetrology
