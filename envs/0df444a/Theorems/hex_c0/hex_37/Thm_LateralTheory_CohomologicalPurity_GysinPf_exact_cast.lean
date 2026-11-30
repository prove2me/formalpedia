-- Prove2me | Theorems.hex_c0.hex_37.Thm_LateralTheory_CohomologicalPurity_GysinPf_exact_cast
-- name    : LateralTheory.CohomologicalPurity.GysinPf.exact_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:43.298788+00:00
-- url     : https://prove2.me/theorems/c037445e-2867-5c58-b91c-d55d523b6b7c
-- title:
--   Gysin Pf: exact cast
-- statement:
--   The Gysin Pf construction uses the exact cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L56-L59

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.GysinPf

theorem LateralTheory.CohomologicalPurity.GysinPf.exact_cast {q : ℕ} {P : Arrow Spc} {a b : ℤ} (i : ℤ) (h : a = b) {M : Type*} [AddCommGroup M]
    (f : M →+ Hs q P a i) (hf : Function.Exact f (Hs.fgt q P a i)) :
    Function.Exact ((castHs i h).comp f) (Hs.fgt q P b i) := by sorry
