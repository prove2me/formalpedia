-- Prove2me | Theorems.hex_54.hex_b4.Thm_LateralTheory_E_ZCovPf_D_cover
-- name    : LateralTheory.E.ZCovPf.D_cover
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:52:59.275378+00:00
-- url     : https://prove2.me/theorems/54b4d10f-e7fc-57e7-92ee-9ecfa0a7279b
-- title:
--   ZCov Pf: D cover
-- statement:
--   The ZCov Pf construction uses the D cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean#L54-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean#L54-L77

import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Definitions.hex_4d.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_ZCovPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineHighPf
open LateralTheory LateralTheory.E LateralTheory.E.ZCovPf
set_option linter.style.haveILetI false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem LateralTheory.E.ZCovPf.D_cover : D 0 ⊔ D 1 = ⊤ := by sorry
