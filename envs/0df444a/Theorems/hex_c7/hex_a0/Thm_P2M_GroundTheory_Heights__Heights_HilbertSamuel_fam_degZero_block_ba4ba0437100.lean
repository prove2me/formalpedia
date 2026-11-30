-- Prove2me | Theorems.hex_c7.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_fam_degZero_block_ba4ba0437100
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_fam_degZero_block_ba4ba0437100
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:05:30.288571+00:00
-- url     : https://prove2.me/theorems/c7a02f62-b12c-4907-85b1-31d4d0e945c0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel fam deg Zero block ba4ba0437100: P2 M Ground Theory Heights  Heights Hilbert Samuel fam deg Zero block ba4ba0437100
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel fam deg Zero block ba4ba0437100 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel fam deg Zero block ba4ba0437100 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockDefectMetricChange.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockDefectMetricChange.lean#L49-L64

import Mathlib
import Definitions.hex_41.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockDefectMetricChange
import Definitions.hex_06.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockRealGramComparison
import Definitions.hex_0e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockComplexGramMetricChange
import Definitions.hex_62.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMixedIntegral
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_17.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockDefectMetricChange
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_fam_degZero_block_ba4ba0437100 (I : AllFam) (hI : I.IsFamily) {P : Ideal (MRing ι)} {n : ℕ}
    (hP : IsArithVar P (n + 1)) (L : Fin n → HermLine ι) (hL : ∀ j, IsSmoothHerm (L j))
    (B : HermLine ι) (hB : IsSmoothHerm B) (hB0 : B.a = 0) :
    I K ι P (n + 1) (Fin.snoc L B) = ptsIntegral P (pot L) fun z => Real.log (B.h z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«fam_degZero_block» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_fam_degZero_block_ba4ba0437100
