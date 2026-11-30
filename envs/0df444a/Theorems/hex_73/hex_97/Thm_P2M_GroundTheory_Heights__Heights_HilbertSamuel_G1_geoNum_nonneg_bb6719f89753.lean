-- Prove2me | Theorems.hex_73.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_geoNum_nonneg_bb6719f89753
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_geoNum_nonneg_bb6719f89753
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:17.273447+00:00
-- url     : https://prove2.me/theorems/7397c748-a173-5fc5-917d-5de89b436769
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G1 geo Num nonneg bb6719f89753: P2 M Ground Theory Heights  Heights Hilbert Samuel G1 geo Num nonneg bb6719f89753
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G1 geo Num nonneg bb6719f89753 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G1 geo Num nonneg bb6719f89753 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/InverseDerivativeContinuity.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/InverseDerivativeContinuity.lean#L22-L33

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_2c.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_InverseDerivativeContinuity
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.G1
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_geoNum_nonneg_bb6719f89753 : ∀ (n : ℕ) (V : Ideal (MRing ι)) (b : Fin n → K → ℤ),
    (∀ j k, 0 ≤ b j k) → 0 ≤ geoNum n V b
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G1».«geoNum_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_geoNum_nonneg_bb6719f89753
