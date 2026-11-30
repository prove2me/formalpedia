-- Prove2me | Theorems.hex_af.hex_10.Thm_ReciprocityTheory_AnForm_R_AffPres_isRegularLocalRing_stalk_iff
-- name    : ReciprocityTheory.AnForm.R.AffPres.isRegularLocalRing_stalk_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T12:32:37.823456+00:00
-- url     : https://prove2.me/theorems/af106f38-b403-4d80-9bc1-427e59163838
-- title:
--   Aff Pres: is Regular Local Ring stalk iff
-- statement:
--   The Aff Pres construction uses the is Regular Local Ring stalk iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/StalkLoc.lean#L195-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/StalkLoc.lean#L195-L207

import Mathlib
import Definitions.hex_1b.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_JacChart
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_1f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLocA
import Definitions.hex_21.hex_6e.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLocB
import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
noncomputable section
variable {W : Scheme.{0}} {s : W ⟶ Spec (.of ℂ)}
open ReciprocityTheory.AnForm.R.AffPres
variable (P : AffPres s)

theorem ReciprocityTheory.AnForm.R.AffPres.isRegularLocalRing_stalk_iff (x : W) (hx : x ∈ P.V) (hc : IsClosed {x}) :
    IsRegularLocalRing (W.presheaf.stalk x) ↔ IsRegularLocalRing (locRing P.K (P.coord x hx)) := by sorry
