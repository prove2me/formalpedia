-- Prove2me | Theorems.hex_97.hex_d7.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_chart_rel
-- name    : PositivityTheory.UnitarySelfGeneration.AlgOv.chart_rel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:22:17.663124+00:00
-- url     : https://prove2.me/theorems/97d75bef-6422-44a7-8ac7-dbf223e1e4bb
-- title:
--   Alg Ov: chart rel
-- statement:
--   The Alg Ov construction uses the chart rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L83-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L83-L121

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem PositivityTheory.UnitarySelfGeneration.AlgOv.chart_rel {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) (c : ∀ k, ι k)
    (hc : ∀ k, z ⟨k, c k⟩ ≠ 0) (g : MRing ι) (hg : aeval (fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩) g = 0) :
    aeval (fun p : Σ k, ι k => z p / z ⟨p.1, c p.1⟩) g = 0 := by sorry
