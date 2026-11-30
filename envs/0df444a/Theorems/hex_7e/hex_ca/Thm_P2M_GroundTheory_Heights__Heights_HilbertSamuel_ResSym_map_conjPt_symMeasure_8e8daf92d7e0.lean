-- Prove2me | Theorems.hex_7e.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_map_conjPt_symMeasure_8e8daf92d7e0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_map_conjPt_symMeasure_8e8daf92d7e0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:25.875119+00:00
-- url     : https://prove2.me/theorems/7eca71a0-4265-5e4c-a172-ff47fc8f789a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym map conj Pt sym Measure 8e8daf92d7e0: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym map conj Pt sym Measure 8e8daf92d7e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym map conj Pt sym Measure 8e8daf92d7e0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym map conj Pt sym Measure 8e8daf92d7e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L279-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L279-L287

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_map_conjPt_symMeasure_8e8daf92d7e0 (d : HSMDatum D Ω κ) : (symMeasure d).map conjPt = symMeasure d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«map_conjPt_symMeasure» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_map_conjPt_symMeasure_8e8daf92d7e0
