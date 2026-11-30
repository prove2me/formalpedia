-- Prove2me | Theorems.hex_ce.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_eval_conjPt_map_int_51102b2feae3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_eval_conjPt_map_int_51102b2feae3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:15:49.437514+00:00
-- url     : https://prove2.me/theorems/ce6b6b82-f8da-52e1-a3b6-debca04d8fb7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym eval conj Pt map int 51102b2feae3: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym eval conj Pt map int 51102b2feae3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym eval conj Pt map int 51102b2feae3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym eval conj Pt map int 51102b2feae3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L132-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L132-L134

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_eval_conjPt_map_int_51102b2feae3 (z : J → ℂ) (f : MvPolynomial J ℤ) :
    eval (conjPt z) (map (Int.castRingHom ℂ) f) = starRingEnd ℂ (eval z (map (Int.castRingHom ℂ) f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«eval_conjPt_map_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_eval_conjPt_map_int_51102b2feae3
