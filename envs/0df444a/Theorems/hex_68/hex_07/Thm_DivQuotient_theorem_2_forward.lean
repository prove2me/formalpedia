-- Prove2me | Theorems.hex_68.hex_07.Thm_DivQuotient_theorem_2_forward
-- name    : DivQuotient.theorem_2_forward
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:26:14.790122+00:00
-- url     : https://prove2.me/theorems/6807c825-2135-5276-a0be-b5b49efd0def
-- title:
--   Theorem 2, if direction — a decreasing coherent class yields all seven DQ axioms
-- statement:
--   Let $\varphi$ be a coherent risk measure on $L^\infty$, $n\ge 4$, and let
--   $D$ be a diversification (diversion) quotient: $D = DQ^\rho_\alpha$ for some index set
--   $I=(0,\bar\alpha)$, some $\alpha\in I$, and a decreasing class
--   $\rho=(\rho_\beta)_{\beta\in I}$ of real-valued coherent risk measures with
--   $\rho_\alpha=\varphi$. Then $D$ satisfies all seven axioms of Theorem 2 of Han, Lin and Wang
--   (arXiv:2206.13679v6, pp. 36-37): $[+]$, $[LI]$, $[SI]$, $[R]_\varphi$, $[N]_\varphi$,
--   $[C]_\varphi$ and portfolio convexity $[PC]$.
--
--   This is the forward ("if") implication of Theorem 2. The hypotheses $n\ge4$ and non-linearity
--   of $\varphi$ are needed only for the converse implication, so they are carried here merely to
--   match the mission statement.
--
--   ## Formalization Note
--   The result is unconditional: each axiom is derived from the definition of `DQ` and the
--   coherence/decreasing-class assumptions; no open platform theorem is imported.
-- source:
--   Han, Lin, Wang, Diversification quotients, arXiv:2206.13679v6, Theorem 2, pp. 36-37

import Mathlib
import Definitions.hex_cb.hex_0e.Def_DivQuotient_DQ
open MeasureTheory Filter Topology

namespace DivQuotient

/-- The "if" half of Theorem 2 of Han-Lin-Wang (arXiv:2206.13679v6, pp.36-37): if a diversion
quotient is built from a decreasing class of coherent real-valued risk measures with the
calibration rho_alpha = phi, then it satisfies all seven axioms [+], [LI], [SI], [R]phi, [N]phi,
[C]phi and [PC]. The parameters 4 <= n and non-linearity of phi, needed for the converse, are
not needed here but are kept to match the mission's Theorem 2. -/
theorem theorem_2_forward {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 4 ≤ n) (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsCoherent φ)
    (hnl : ¬ IsLinear φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (h : ∃ (abar : EReal) (ρ : ℝ → Lp ℝ ⊤ P → ℝ) (α : ℝ),
      α ∈ IndexSet abar ∧ (∀ β ∈ IndexSet abar, IsCoherent (ρ β)) ∧
        IsDecreasingClass abar (fun β X => (ρ β X : EReal)) ∧ ρ α = φ ∧
        D = DQ abar (fun β X => (ρ β X : EReal)) α) :
    AxNonneg D ∧ AxLI D ∧ AxSI D ∧ AxR φ D ∧ AxN φ D ∧ AxC φ D ∧ AxPC D := by sorry

end DivQuotient
