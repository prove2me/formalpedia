-- Prove2me | Theorems.hex_72.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_top_sub_top_blockMixPot_a2a8b253ce1a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_top_sub_top_blockMixPot_a2a8b253ce1a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:04:42.472138+00:00
-- url     : https://prove2.me/theorems/72781464-10bf-598a-996f-4f02a78008e4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel top sub top block Mix Pot a2a8b253ce1a: P2 M Ground Theory Heights  Heights Hilbert Samuel top sub top block Mix Pot a2a8b253ce1a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel top sub top block Mix Pot a2a8b253ce1a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel top sub top block Mix Pot a2a8b253ce1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockDefectMetricChange.lean#L129-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockDefectMetricChange.lean#L129-L189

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_top_sub_top_blockMixPot_a2a8b253ce1a (hInt : PtsIntegrableStatement) (I : AllFam) (hI : I.IsFamily)
    {P : Ideal (MRing ι)} {D : ℕ} (hP : IsArithVar P (D + 1)) {A A' C : HermLine ι} (hA : IsSmoothHerm A)
    (hA' : IsSmoothHerm A') (hC : IsSmoothHerm C) (ha : A.a = C.a) (ha' : A'.a = C.a)
    (hv : ∀ z, C.h z = 0 → A.h z = 0) (hv' : ∀ z, C.h z = 0 → A'.h z = 0) :
    I K ι P (D + 1) (fun _ => A') - I K ι P (D + 1) (fun _ => A) = ∑ i ∈ Finset.range (D + 1),
      ptsIntegral P (blockMixPot A A' D i) fun z => Real.log (A'.h z / A.h z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«top_sub_top_blockMixPot» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_top_sub_top_blockMixPot_a2a8b253ce1a
