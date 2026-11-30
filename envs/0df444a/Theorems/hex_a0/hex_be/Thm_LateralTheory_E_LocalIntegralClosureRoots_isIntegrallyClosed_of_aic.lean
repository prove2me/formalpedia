-- Prove2me | Theorems.hex_a0.hex_be.Thm_LateralTheory_E_LocalIntegralClosureRoots_isIntegrallyClosed_of_aic
-- name    : LateralTheory.E.LocalIntegralClosureRoots.isIntegrallyClosed_of_aic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:06:05.896735+00:00
-- url     : https://prove2.me/theorems/a0becca6-fb13-4062-8827-3f2a1cffee9f
-- title:
--   Local Integral Closure Roots: is Integrally Closed of aic
-- statement:
--   The Local Integral Closure Roots construction uses the is Integrally Closed of aic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalIntegralClosureRoots.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalIntegralClosureRoots.lean#L32-L36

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

theorem LateralTheory.E.LocalIntegralClosureRoots.isIntegrallyClosed_of_aic (A : Type) [CommRing A] [IsDomain A] (h : GlobalTheory.EtC.AIC A) :
    IsIntegrallyClosed A := by sorry
