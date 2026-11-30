-- Prove2me | Theorems.hex_9b.hex_58.Thm_LateralTheory_E_LocalIntegralClosureRoots_LocAIC_of
-- name    : LateralTheory.E.LocalIntegralClosureRoots.LocAIC_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:05:51.397145+00:00
-- url     : https://prove2.me/theorems/9b58da87-726e-5675-b2e4-916be3baaaa4
-- title:
--   Local Integral Closure Roots: Loc AIC of
-- statement:
--   The Local Integral Closure Roots construction uses the Loc AIC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalIntegralClosureRoots.lean#L38-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalIntegralClosureRoots.lean#L38-L80

import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
import Definitions.hex_33.hex_a0.Def_Development_EtaleCohomology_EtaleSheaves_LocalIntegralClosureRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LocalIntegralClosureRoots

theorem LateralTheory.E.LocalIntegralClosureRoots.LocAIC_of : NormPf.AICPf.LocAIC := by sorry
