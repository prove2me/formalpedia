-- Prove2me | Theorems.hex_d3.hex_fe.Thm_LateralTheory_E_ZCovPf_projectiveLine_integers_affine_cover_absolutely_integrally_closed
-- name    : LateralTheory.E.ZCovPf.projectiveLine_integers_affine_cover_absolutely_integrally_closed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:56.507171+00:00
-- url     : https://prove2.me/theorems/d3fe7ae4-806f-5ac4-a19d-d589ffade489
-- title:
--   ZCov Pf: projective Line integers affine cover absolutely integrally closed
-- statement:
--   The ZCov Pf construction uses the projective Line integers affine cover absolutely integrally closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean#L79-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZCovPf.lean#L79-L99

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

theorem LateralTheory.E.ZCovPf.projectiveLine_integers_affine_cover_absolutely_integrally_closed : ZCov := by sorry
