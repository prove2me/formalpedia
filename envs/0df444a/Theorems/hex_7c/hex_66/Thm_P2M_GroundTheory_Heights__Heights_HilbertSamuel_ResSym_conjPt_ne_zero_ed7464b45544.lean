-- Prove2me | Theorems.hex_7c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_ne_zero_ed7464b45544
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_ne_zero_ed7464b45544
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:08:45.902312+00:00
-- url     : https://prove2.me/theorems/7c661008-d652-4af4-8799-94b131a70c96
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym conj Pt ne zero ed7464b45544: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym conj Pt ne zero ed7464b45544
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym conj Pt ne zero ed7464b45544 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym conj Pt ne zero ed7464b45544 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L127-L130

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_ne_zero_ed7464b45544 {z : J → ℂ} (hz : z ≠ 0) : conjPt z ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«conjPt_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_ne_zero_ed7464b45544
