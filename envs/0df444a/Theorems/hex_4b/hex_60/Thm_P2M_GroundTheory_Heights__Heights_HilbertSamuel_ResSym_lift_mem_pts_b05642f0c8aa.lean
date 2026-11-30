-- Prove2me | Theorems.hex_4b.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_lift_mem_pts_b05642f0c8aa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_lift_mem_pts_b05642f0c8aa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:15:56.774065+00:00
-- url     : https://prove2.me/theorems/4b607da9-00e2-5769-b14b-9a2cab729ddc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym lift mem pts b05642f0c8aa: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym lift mem pts b05642f0c8aa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym lift mem pts b05642f0c8aa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym lift mem pts b05642f0c8aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L167-L172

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
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_lift_mem_pts_b05642f0c8aa (d : HSMDatum D Ω κ) {y₀ y : d.R.X} (hy : y ∈ d.R.U y₀) :
    d.R.lift y₀ y ∈ pts (coordIdeal ℤ d.x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«lift_mem_pts» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_lift_mem_pts_b05642f0c8aa
