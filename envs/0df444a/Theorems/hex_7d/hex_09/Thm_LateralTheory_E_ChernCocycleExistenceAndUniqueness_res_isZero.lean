-- Prove2me | Theorems.hex_7d.hex_09.Thm_LateralTheory_E_ChernCocycleExistenceAndUniqueness_res_isZero
-- name    : LateralTheory.E.ChernCocycleExistenceAndUniqueness.res_isZero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:53.737785+00:00
-- url     : https://prove2.me/theorems/7d09d9df-d776-5d25-b494-795c1ba07057
-- title:
--   Chern Cocycle Existence And Uniqueness: res is Zero
-- statement:
--   The Chern Cocycle Existence And Uniqueness construction uses the res is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassSpecialization.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassSpecialization.lean#L37-L38

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_b3.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassSpecialization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleExistenceAndUniqueness
open LateralTheory.E.CupProductRingLaws
variable {R : Type} [CommRing R]

theorem LateralTheory.E.ChernCocycleExistenceAndUniqueness.res_isZero (F : Shv R) (s : ℤ) (hs : s < 0) : IsZero ((res R F).X s) := by sorry
