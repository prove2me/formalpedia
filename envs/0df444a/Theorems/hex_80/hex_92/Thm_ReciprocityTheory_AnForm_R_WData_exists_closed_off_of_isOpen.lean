-- Prove2me | Theorems.hex_80.hex_92.Thm_ReciprocityTheory_AnForm_R_WData_exists_closed_off_of_isOpen
-- name    : ReciprocityTheory.AnForm.R.WData.exists_closed_off_of_isOpen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:29:20.939385+00:00
-- url     : https://prove2.me/theorems/809232cd-6002-4445-90e4-82ad9c60c1d7
-- title:
--   WData: exists closed off of is Open
-- statement:
--   The WData construction uses the exists closed off of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOffOfIsOpen.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOffOfIsOpen.lean#L25-L43

import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Definitions.hex_3b.hex_6b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOffOfIsOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)

theorem ReciprocityTheory.AnForm.R.WData.exists_closed_off_of_isOpen (N : Set w.W) (hN : IsOpen N) (hne : N.Nonempty) :
    ∃ x' : w.M, x'.1 ∈ N ∧ w.π.base x'.1 ∉ (projB P D hP : Set (projX P hP)) := by sorry
