-- Prove2me | Theorems.hex_6e.hex_23.Thm_ReciprocityTheory_AnForm_R_AffPres_zero_bdIdeal_iff
-- name    : ReciprocityTheory.AnForm.R.AffPres.zero_bdIdeal_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:45:35.134091+00:00
-- url     : https://prove2.me/theorems/6e237f01-7b08-5209-804f-f30260179258
-- title:
--   Aff Pres: zero bd Ideal iff
-- statement:
--   The Aff Pres construction uses the zero bd Ideal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsBasicOpenCover.lean#L123-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsBasicOpenCover.lean#L123-L137

import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_a0.hex_49.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IsOpenAlt
import Definitions.hex_18.hex_cd.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsMulMemOfAlgebraMapLocRingEqZero
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace IrreducibleComponentPreimages
noncomputable section
variable {W : Scheme.{0}}
variable {s : W ⟶ Spec (.of ℂ)}

theorem ReciprocityTheory.AnForm.R.AffPres.zero_bdIdeal_iff [LocallyOfFiniteType s] (P : AffPres s) (Z : W.IdealSheafData)
    (x : W) (hx : x ∈ P.V) (hc : IsClosed ({x} : Set W)) :
    (∀ g ∈ P.bdIdeal Z, eval (P.coord x hx) g = 0) ↔ x ∈ (Z.support : Set W) := by sorry
