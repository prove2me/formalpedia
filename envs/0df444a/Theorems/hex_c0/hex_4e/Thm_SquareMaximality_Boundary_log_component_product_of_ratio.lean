-- Prove2me | Theorems.hex_c0.hex_4e.Thm_SquareMaximality_Boundary_log_component_product_of_ratio
-- name    : SquareMaximality.Boundary.log_component_product_of_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:15:39.834182+00:00
-- url     : https://prove2.me/theorems/c04e6a6c-ed47-5f2f-bc9a-7597146b4030
-- title:
--   Boundary: log component product of ratio
-- statement:
--   Taking logarithms turns the component-product probability estimate into
--   the additive inequality used by `HullFactorData`.  Positivity is explicit, so
--   no zero-count case is hidden in the logarithm step.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Assembly.lean#L23-L53
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Assembly.lean#L23-L53

import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.log_component_product_of_ratio
    {m a b c : ℕ} {f : Fin m → ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hf : ∀ i, 0 < f i)
    (hprod : (a : ℝ) / (b : ℝ) ≤
      ((c : ℝ) / (b : ℝ)) * ∏ i, ((f i : ℝ) / (b : ℝ))) :
    Real.log (a : ℝ) - Real.log (b : ℝ) ≤
      (Real.log (c : ℝ) - Real.log (b : ℝ)) +
        ∑ i, (Real.log (f i : ℝ) - Real.log (b : ℝ)) := by sorry
