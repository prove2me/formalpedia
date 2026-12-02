-- Prove2me | Theorems.hex_8a.hex_3a.Thm_UnitaryProducts_projector_leakage_comparison
-- name    : UnitaryProducts.projector_leakage_comparison
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:13.262997+00:00
-- url     : https://prove2.me/theorems/8a3a203b-03fa-50a4-8349-ad6fe92b4b64
-- title:
--   Unitary Products: projector leakage comparison
-- statement:
--   Same-projector comparison for arbitrary matrices: if $\|W-V\|\le e$ then the leakages
--   $\|(1-Q)WP\|$ and $\|(1-Q)VP\|$ differ by at most $e$, because $1-Q$ and $P$ are contractions.
--   This is the two-sided comparison at the start of Section 3.3.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/SimulationError.lean#L44-L57
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/SimulationError.lean#L44-L57

module
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.projector_leakage_comparison {W V P Q : 𝕄} {e : ℝ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hWV : ‖W - V‖ ≤ e) :
    |‖(1 - Q) * W * P‖ - ‖(1 - Q) * V * P‖| ≤ e := by sorry
