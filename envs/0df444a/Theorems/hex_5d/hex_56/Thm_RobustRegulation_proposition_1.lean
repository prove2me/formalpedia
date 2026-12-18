-- Prove2me | Theorems.hex_5d.hex_56.Thm_RobustRegulation_proposition_1
-- name    : RobustRegulation.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:28.793678+00:00
-- url     : https://prove2.me/theorems/5d567d93-94a1-505c-a732-9b7c2c00f70c
-- title:
--   Proposition 1 — unit-demand mandate/no-intervention cutoff and the $\mu$ subsidy
-- statement:
--   In the unit-demand model with $\mu>0$, write $q^{LF}(\theta)=\mathbf 1_{\{v(\theta)>c\}}$. Under unknown and negative selection, an optimal allocation is a mandate when $\mu\ge\mathbb E_F[(c-v(\theta))_+]$ and is $q^{LF}$ when the inequality is strict in the other direction. Under positive selection, the strict-cutoff allocation $\mathbf 1_{\{v(\theta)>c-\mu\}}$ is optimal and is implemented by a uniform subsidy $\mu$.
--
--   Differences from the source:
--   - encoding: Expectations and implementability are written in economic notation. → Expectations are Bochner integrals and implementability is the full IC predicate.; reason: This is the direct measurable encoding, retaining the weak equality branch and strict cutoffs.
--   - encoding: Allocations agreeing F-almost everywhere are identified (PDF p. 9). → Implementable allocations are required to be F-a.e. measurable (AEMeasurable) rather than Borel measurable everywhere.; reason: The displayed allocations are built from model fields (demand, v) that are constrained only on Θ; a.e.-measurability matches the a.e. identification.
--   - encoding: M₊ and M₋ test against every bounded nondecreasing φ : Θ → ℝ (PDF p. 10). → The test functions are the bounded, measurable, coordinatewise nondecreasing φ on Θ.; reason: E_F[(m−μ)φ] presupposes measurability; every bounded nondecreasing φ is F-a.e. equal to a Borel nondecreasing one (F has a density), so the sets coincide.
--   - generalization: v : Θ → ℝ₊ is continuous and increasing in the product order (PDF p. 21). → v is nonnegative, continuous on Θ and nondecreasing (MonotoneOn) on Θ.; reason: The paper writes "strictly" when it means strict (e.g. p. 11), so "increasing" most likely means nondecreasing; under a strict reading the Lean hypothesis contains every strictly increasing v, so the statement specializes to the source in either reading.
-- source:
--   arXiv:2603.15832v2, Proposition 1, printed p. 20, PDF p. 21

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

open MeasureTheory

namespace RobustRegulation

/-- Kang (2026), Proposition 1, printed p. 20 (PDF p. 21). -/
theorem proposition_1 (M : UnitDemandModel) (μ : ℝ) (hμ : 0 < μ) :
    let loss := ∫ θ, max (M.c - M.v θ) 0 ∂M.env.F
    let qLF : UnitAllocation M := fun θ => if M.v θ > M.c then 1 else 0
    let q0 : UnitAllocation M := if μ ≥ loss then fun _ => 1 else qLF
    UnitOptimal M μ .unknown q0 ∧ UnitOptimal M μ .negative q0 ∧
    let qplus : UnitAllocation M := fun θ => if M.v θ > M.c - μ then 1 else 0
    UnitOptimal M μ .positive qplus ∧
    UnitLinearPriceImplements M (M.c - μ) qplus := by sorry

end RobustRegulation
