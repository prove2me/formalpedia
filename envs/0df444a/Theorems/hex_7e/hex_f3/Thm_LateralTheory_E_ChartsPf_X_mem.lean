-- Prove2me | Theorems.hex_7e.hex_f3.Thm_LateralTheory_E_ChartsPf_X_mem
-- name    : LateralTheory.E.ChartsPf.X_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:10.145139+00:00
-- url     : https://prove2.me/theorems/7ef31738-693e-5c3f-87ba-26a4c7c7ec8b
-- title:
--   Charts Pf: X mem
-- statement:
--   The Charts Pf construction uses the X mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsPf.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsPf.lean#L13-L14

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_96.hex_98.Def_Development_EtaleCohomology_EtaleSheaves_ChartsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.ChartsPf
attribute [local instance] MvPolynomial.gradedAlgebra

theorem LateralTheory.E.ChartsPf.X_mem (i : Fin 2) : (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℤ 1 := by sorry
