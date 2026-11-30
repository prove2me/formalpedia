-- Prove2me | Theorems.hex_b1.hex_9a.Thm_LateralTheory_E_ChartsPf_D_cover
-- name    : LateralTheory.E.ChartsPf.D_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:54:09.503113+00:00
-- url     : https://prove2.me/theorems/b19a92c6-ff8d-55fd-b543-37c081f79407
-- title:
--   Charts Pf: D cover
-- statement:
--   The Charts Pf construction uses the D cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsPf.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsPf.lean#L19-L30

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

theorem LateralTheory.E.ChartsPf.D_cover : ⨆ i, D i = ⊤ := by sorry
