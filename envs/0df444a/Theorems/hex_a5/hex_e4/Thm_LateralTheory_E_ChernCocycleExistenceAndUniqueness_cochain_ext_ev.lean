-- Prove2me | Theorems.hex_a5.hex_e4.Thm_LateralTheory_E_ChernCocycleExistenceAndUniqueness_cochain_ext_ev
-- name    : LateralTheory.E.ChernCocycleExistenceAndUniqueness.cochain_ext_ev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:47.824243+00:00
-- url     : https://prove2.me/theorems/a5e42d51-fd11-5c22-aaea-389e1264bc53
-- title:
--   Chern Cocycle Existence And Uniqueness: cochain ext ev
-- statement:
--   The Chern Cocycle Existence And Uniqueness construction uses the cochain ext ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassSpecialization.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassSpecialization.lean#L23-L35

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

theorem LateralTheory.E.ChernCocycleExistenceAndUniqueness.cochain_ext_ev {E : Spc} {I : Cx R} {n : ℤ} (α β : Cochain ((chains R).obj E) I n)
    (hev : ∀ (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U), ev α p s h U x = ev β p s h U x) :
    α = β := by sorry
