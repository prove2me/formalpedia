-- Prove2me | Theorems.hex_89.hex_93.Thm_LateralTheory_E_LocalIntegralClosureRoots_root_mem
-- name    : LateralTheory.E.LocalIntegralClosureRoots.root_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:06:10.835342+00:00
-- url     : https://prove2.me/theorems/89930cbc-91bb-5cd7-a659-5e528b4418d2
-- title:
--   Local Integral Closure Roots: root mem
-- statement:
--   The Local Integral Closure Roots construction uses the root mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalIntegralClosureRoots.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalIntegralClosureRoots.lean#L8-L30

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

theorem LateralTheory.E.LocalIntegralClosureRoots.root_mem (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] (h : GlobalTheory.EtC.AIC A) :
    ∀ (n : ℕ) (p : A[X]), p.natDegree = n → p.Monic → ∀ x : K, aeval x p = 0 →
      ∃ a : A, algebraMap A K a = x := by sorry
