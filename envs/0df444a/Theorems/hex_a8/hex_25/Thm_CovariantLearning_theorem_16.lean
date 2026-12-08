-- Prove2me | Theorems.hex_a8.hex_25.Thm_CovariantLearning_theorem_16
-- name    : CovariantLearning.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:51.489664+00:00
-- url     : https://prove2.me/theorems/a82509cb-1853-504f-84f6-27413955e65c
-- title:
--   Theorem 16 — B_{t,q} + q-mode heterodyne = g_{t+q}(s)ds ⊗ Hayashi POVM in polar coordinates
-- statement:
--   **Theorem 16** (exact realization of the Hayashi measurement via heterodyne measurement), arXiv:2609.39280v1, pp. 42-43. Applying `B_{t,q}` and heterodyne detection of every mode induces the POVM `E_{t,q}(dα) = π^{-q} B†_{t,q} Π_t |α⟩⟨α| Π_t B_{t,q} d^{2q}α` on `Sym^t(ℂ^q)`. In polar coordinates `s = ‖α‖₂²`, `u = α/√s` (`α ≠ 0`), `E_{t,q}(ds, du) = g_{t+q}(s) ds H_{t,q}(du)` and `E_{t,q}({0}) = 0`; hence for every density operator supported on `Sym^t(ℂ^q)` the law of `u` is the Hayashi law, `s ∼ Gamma(t + q, 1)` independently of `u` and of the input, and `α = 0` has probability zero.
--
--   Differences from the source:
--   - generalization: context t ≥ 1, q ≥ 2 (Sec. 2.4) → every t ∈ ℕ and q ≥ 1; reason: the identity holds verbatim; specializes to the paper's range
--   - encoding: the POVM E_{t,q}(dα) and the polar identity E(ds,du) = g_{t+q}(s)ds H_{t,q}(du) → operator identity on product sets {α ≠ 0, s ∈ S, u ∈ A} plus E({0}) = 0, and the law identity (pushforward under α ↦ (s,u) equals Gamma(t+q,1) ⊗ Hayashi law) for every density operator supported on Sym^t; reason: rendering of a measure identity on rectangles; the "Thus" sentence is the law identity
--   - encoding: heterodyne measurement on each mode (Lemma 17's POVM π^{-1}|α⟩⟨α|d²α) → the density π^{-q} B† Π_t|α⟩⟨α|Π_t B with respect to Lebesgue measure on ℂ^q; reason: Eq. (301), first line
-- source:
--   arXiv:2609.39280v1, Theorem 16, p. 42

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 16** (exact realization of the Hayashi measurement via heterodyne measurement),
arXiv:2609.39280v1, pp. 42-43. Applying `B_{t,q}` and heterodyne detection of every mode induces
the POVM `E_{t,q}(dα) = π^{-q} B†_{t,q} Π_t |α⟩⟨α| Π_t B_{t,q} d^{2q}α` on `Sym^t(ℂ^q)`. In polar
coordinates `s = ‖α‖₂²`, `u = α/√s` (`α ≠ 0`), `E_{t,q}(ds, du) = g_{t+q}(s) ds H_{t,q}(du)` and
`E_{t,q}({0}) = 0`; hence for every density operator supported on `Sym^t(ℂ^q)` the law of `u` is
the Hayashi law, `s ∼ Gamma(t + q, 1)` independently of `u` and of the input, and `α = 0` has
probability zero. -/
theorem theorem_16 (t q : ℕ) (hq : 1 ≤ q) :
    (∀ S : Set ℝ, MeasurableSet S → ∀ A : Set (Fin q → ℂ), MeasurableSet A →
      hetOp t q ({α | α ≠ 0} ∩ polar ⁻¹' (S ×ˢ A)) =
        ((∫ s in S ∩ Set.Ioi 0, gammaDens (t + q) s : ℝ) : ℂ) • hayashiOp t q A) ∧
    hetOp t q {0} = 0 ∧
    (∀ ρ : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ, IsDensity ρ →
      SupportedOn (symSubspace t (Fin q)) ρ →
      (hetLaw t q ρ).map polar = (ProbabilityTheory.gammaMeasure (t + q) 1).prod (hayashiLaw t ρ) ∧
      hetLaw t q ρ {0} = 0) := by sorry

end CovariantLearning
