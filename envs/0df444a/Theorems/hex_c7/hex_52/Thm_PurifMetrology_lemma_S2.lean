-- Prove2me | Theorems.hex_c7.hex_52.Thm_PurifMetrology_lemma_S2
-- name    : PurifMetrology.lemma_S2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:29:06.719498+00:00
-- url     : https://prove2.me/theorems/c7529218-e3bc-5647-b11b-e1cc0336ccbc
-- title:
--   Lemma S2 — the chart $\varphi\mapsto\exp(-i\sum\varphi_iH_i)$ is injective near $0$ in $\mathrm{PU}(r)$ (1) and covers a $d_{\mathrm{PU}}$-ball around $\mathbb 1$ (2)
-- statement:
--   Let {H_i}_{i=1}^{r²−1} be a basis of the traceless Hermitian r×r matrices. (1) There is κ₄ > 0 such that the map φ ↦ exp(−i Σ φ_i H_i) ∈ PU(r) is injective on {‖φ‖ ≤ κ₄}: if ‖φ‖, ‖φ′‖ ≤ κ₄ and exp(−i Σ φ_i H_i) equals exp(−i Σ φ′_i H_i) up to a phase, then φ = φ′. (2) For every κ₃ > 0 there is κ₂ > 0 such that every unitary U with d_PU(U, 1) < κ₂ equals exp(−i Σ φ_i H_i) in PU(r) (up to a phase) for some φ with ‖φ‖ < κ₃.
--
--   Differences from the source:
--   - encoding: U, Ǔ ∈ PU(r) = U(r)/U(1), d_PU(U, U0) = min_α ‖U − U0 e^{iα}‖ (‖·‖ = ‖·‖∞) → U : Matrix.unitaryGroup (Fin r) ℂ; dPU U U0 = ⨅ α : ℝ, ‖U − exp(iα) • U0‖ with the operator norm of toEuclideanCLM; equality in PU(r) = PhaseEq (equal up to a phase); reason: dPU and PhaseEq are invariant under phases, so they are functions on PU(r); the infimum over the circle is attained, so ⨅ is the min
-- source:
--   arXiv:2605.03975v3, Lemma S2, SM p. 3 (PDF 11)

import Mathlib
import Definitions.hex_32.hex_60.Def_PurifMetrology_paramC

namespace PurifMetrology

open Matrix

/-- **Lemma S2** (arXiv:2605.03975v3, SM p. 3, PDF 11).  For a basis `{H_i}_{i=1}^{r²−1}` of the
traceless Hermitian `r × r` matrices:
(1) there is `κ₄ > 0` such that `φ ↦ exp(−i Σ φ_i H_i) ∈ PU(r)` is injective on `‖φ‖ ≤ κ₄`;
(2) for every `κ₃ > 0` there is `κ₂ > 0` such that every unitary `U` with `d_PU(U, 1) < κ₂` equals
`exp(−i Σ φ_i H_i)` in `PU(r)` for some `‖φ‖ < κ₃`. -/
theorem lemma_S2 {r : ℕ} (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (hH : IsTracelessHermitianBasis H) :
    (∃ κ₄ : ℝ, 0 < κ₄ ∧ ∀ φ φ' : EuclideanSpace ℝ (Fin (r ^ 2 - 1)),
      ‖φ‖ ≤ κ₄ → ‖φ'‖ ≤ κ₄ → PhaseEq (expChart H φ) (expChart H φ') → φ = φ') ∧
    (∀ κ₃ : ℝ, 0 < κ₃ → ∃ κ₂ : ℝ, 0 < κ₂ ∧
      ∀ U : Matrix.unitaryGroup (Fin r) ℂ, dPU (U : Matrix (Fin r) (Fin r) ℂ) 1 < κ₂ →
        ∃ φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1)), ‖φ‖ < κ₃ ∧
          PhaseEq (U : Matrix (Fin r) (Fin r) ℂ) (expChart H φ)) := by sorry

end PurifMetrology
