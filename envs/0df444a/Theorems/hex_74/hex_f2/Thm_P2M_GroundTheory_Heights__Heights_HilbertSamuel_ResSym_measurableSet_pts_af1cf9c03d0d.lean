-- Prove2me | Theorems.hex_74.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_measurableSet_pts_af1cf9c03d0d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_measurableSet_pts_af1cf9c03d0d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:22.025524+00:00
-- url     : https://prove2.me/theorems/74f2e338-6e9e-5c97-a587-cf667ce01694
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym measurable Set pts af1cf9c03d0d: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym measurable Set pts af1cf9c03d0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym measurable Set pts af1cf9c03d0d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym measurable Set pts af1cf9c03d0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L142-L152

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
variable {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_measurableSet_pts_af1cf9c03d0d (x : J → Ω) : MeasurableSet (pts (coordIdeal ℤ x)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«measurableSet_pts» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_measurableSet_pts_af1cf9c03d0d
