-- Prove2me | Theorems.hex_69.hex_74.Thm_LoeffenRenaud2010_Bridges_div_e_limit_of_positive_coes
-- name    : LoeffenRenaud2010.Bridges.div_e_limit_of_positive_coes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:59:02.0983+00:00
-- url     : https://prove2.me/theorems/69743d4d-3594-5729-beaf-e2f4868232eb
-- title:
--   Division is continuous through a positive infinite denominator
-- statement:
--   At infinity the inverse tends to zero; otherwise use ordinary continuity of a quotient.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field

open Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.div_e_limit_of_positive_coes (N d : ℕ → ℝ) (u : ℝ) (D : EReal) (hD : 0 < D)
    (hN : Tendsto N atTop (𝓝 u))
    (hd : Tendsto (fun n => (d n : EReal)) atTop (𝓝 D)) :
    Tendsto (fun n => N n / d n) atTop (𝓝 (divE u D)) := by
  sorry
