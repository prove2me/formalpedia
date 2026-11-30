-- Prove2me | Theorems.hex_bf.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_baseToLoc_toBase_7faf5b7bd565
-- name    : P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_baseToLoc_toBase_7faf5b7bd565
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T04:42:19.143463+00:00
-- url     : https://prove2.me/theorems/bffb6290-5d3b-4c0e-bdc8-bab6ff28722f
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Chart Torsion base To Loc to Base 7faf5b7bd565: P2 M Ground Theory Heights  Heights Vertical Chart Torsion base To Loc to Base 7faf5b7bd565
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Chart Torsion base To Loc to Base 7faf5b7bd565 construction uses the P2 M Ground Theory Heights  Heights Vertical Chart Torsion base To Loc to Base 7faf5b7bd565 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/VerticalDivisors/PChartTorsion.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/VerticalDivisors/PChartTorsion.lean#L81-L83

import Mathlib
import Definitions.hex_06.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Statements
import Definitions.hex_91.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PChartTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.Vertical.ChartTorsion
variable {D : Type} [CommRing D] {n : ℕ} (k : ℕ) (P : Ideal (MvPolynomial (Fin n) D)) (j : Fin n)

theorem P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_baseToLoc_toBase_7faf5b7bd565 (p : MvPolynomial (Fin n) D) :
    baseToLoc k P j (toBase P j p) = toLoc k P j (rename Sum.inl p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Vertical».«ChartTorsion».«baseToLoc_toBase» := P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_baseToLoc_toBase_7faf5b7bd565
