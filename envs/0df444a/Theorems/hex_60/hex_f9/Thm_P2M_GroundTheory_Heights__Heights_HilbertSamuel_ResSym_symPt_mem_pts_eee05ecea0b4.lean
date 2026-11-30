-- Prove2me | Theorems.hex_60.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_symPt_mem_pts_eee05ecea0b4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_symPt_mem_pts_eee05ecea0b4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:22.931222+00:00
-- url     : https://prove2.me/theorems/60f93e0c-415a-52dc-88a4-aefe6e9dff10
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym sym Pt mem pts eee05ecea0b4: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym sym Pt mem pts eee05ecea0b4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym sym Pt mem pts eee05ecea0b4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym sym Pt mem pts eee05ecea0b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L218-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L218-L221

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_symPt_mem_pts_eee05ecea0b4 (d : HSMDatum D Ω κ) (y : d.R.X) : symPt d y ∈ pts (coordIdeal ℤ d.x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«symPt_mem_pts» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_symPt_mem_pts_eee05ecea0b4
