-- Prove2me | Theorems.hex_6d.hex_46.Thm_ReciprocityTheory_AnForm_R_ds_gen_of_span
-- name    : ReciprocityTheory.AnForm.R.ds_gen_of_span
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:09:01.172666+00:00
-- url     : https://prove2.me/theorems/6d46ad81-52fc-44ac-9d8f-3f554a5fdf35
-- title:
--   R: ds gen of span
-- statement:
--   The R construction uses the ds gen of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/DivSheafA.lean#L151-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/DivSheafA.lean#L151-L186

import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_10.hex_bd.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheafA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open AlgebraicGeometry CategoryTheory
noncomputable section
universe u

theorem ReciprocityTheory.AnForm.R.ds_gen_of_span {S : Type*} [CommRing S] [IsLocalRing S] (A : Set S) (t : S)
    (ht0 : t ∈ nonZeroDivisors S) (hA : Ideal.span A = Ideal.span {t}) :
    ∃ y ∈ A, ∃ c : Sˣ, y = c * t := by sorry
