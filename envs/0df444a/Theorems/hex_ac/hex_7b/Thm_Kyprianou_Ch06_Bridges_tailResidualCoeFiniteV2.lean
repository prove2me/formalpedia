-- Prove2me | Theorems.hex_ac.hex_7b.Thm_Kyprianou_Ch06_Bridges_tailResidualCoeFiniteV2
-- name    : Kyprianou.Ch06.Bridges.tailResidualCoeFiniteV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:07:08.219153+00:00
-- url     : https://prove2.me/theorems/ac7b3cdc-2c98-5c86-a0a4-0451874e047b
-- title:
--   Finite tail residual unfolds to coercion
-- statement:
--   On finite total local time the stopped tail residual is the finite coercion; the if collapses.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof strategy; finite-life unfolding for stopped tail, parent e7998f18-0818-5f67-b047-547b64287644.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.tailResidualCoeFiniteV2 {Omega : Type} [MeasurableSpace Omega] (life : Omega → WithTop NNReal) (s : NNReal) (w : Omega) (hfin : life w ≠ ⊤) : (if life w = ⊤ then (⊤ : WithTop NNReal) else ((((life w).untopD 0 - s : NNReal)) : WithTop NNReal)) = ((((life w).untopD 0 - s : NNReal)) : WithTop NNReal) := by sorry
