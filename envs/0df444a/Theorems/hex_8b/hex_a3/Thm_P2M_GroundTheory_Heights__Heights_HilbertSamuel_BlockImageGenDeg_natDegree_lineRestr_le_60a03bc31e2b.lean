-- Prove2me | Theorems.hex_8b.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_natDegree_lineRestr_le_60a03bc31e2b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_natDegree_lineRestr_le_60a03bc31e2b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:18.947848+00:00
-- url     : https://prove2.me/theorems/8ba30a03-7b56-58d3-af27-90b85b84c67a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg nat Degree line Restr le 60a03bc31e2b: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg nat Degree line Res
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg nat Degree line Restr le 60a03bc31e2b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg nat Degree line Restr le 60a03bc31e2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageGenDeg.lean#L69-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageGenDeg.lean#L69-L82

import Mathlib
import Definitions.hex_7c.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageGenDeg
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_9d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageHilb
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_bd.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolySandwich
import Definitions.hex_a0.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageGenDeg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageGenDeg
open GroundTheory.Heights₂.Heights.NumbersDVR (hilbFn mixedDiff diffStep eventualValue intNum)
open fwdDiff

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_natDegree_lineRestr_le_60a03bc31e2b {K : Type*} [DecidableEq K] (p : MvPolynomial K ℚ) (k₀ : K) (m : K → ℚ) :
    (lineRestr p k₀ m).natDegree ≤ p.totalDegree := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageGenDeg».«natDegree_lineRestr_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_natDegree_lineRestr_le_60a03bc31e2b
