-- Prove2me | Theorems.hex_82.hex_ce.Thm_GlobalTheory_HermLB_IsArithHeight_recursion_sec
-- name    : GlobalTheory.HermLB.IsArithHeight.recursion_sec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:25:09.447481+00:00
-- url     : https://prove2.me/theorems/82ce8632-bef2-58d2-a6e5-7c7dc2b019f0
-- title:
--   Is Arith Height: recursion sec
-- statement:
--   The Is Arith Height construction uses the recursion sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsClosedImmersionGenericPoint.lean#L1041-L1057
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsClosedImmersionGenericPoint.lean#L1041-L1057

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_59.hex_c2.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpaCHessComp
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_61.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_DetUpdateColEq
import Definitions.hex_b0.hex_bc.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_OfRealNormSqSumMul
import Definitions.hex_37.hex_67.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxA
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V cHess leviV)
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff ENNReal
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.HermLB
variable {L : HermLB p} {h : X → ℝ} {Z : Scheme.{0}} (i : Z ⟶ X) [IsIntegral Z]
  [IsLocallyNoetherian Z] (u : L.B.Sec) (hu : genericPoint Z ∈ nonzeroLocus (_root_.GlobalTheory.secPull u i))

theorem GlobalTheory.HermLB.IsArithHeight.recursion_sec (H : L.IsArithHeight h) [IsClosedImmersion i]
    (hc : CharZero Γ(Z, ⊤)) {e : ℕ} (he : 1 ≤ e) (hd : topologicalKrullDim Z = (e + 1 : ℕ)) :
    (∀ σ, ((L.restr i).φ σ).ChernIntegrableOn e (ptsIn _ σ (nonzeroLocus (_root_.GlobalTheory.secPull u i))) fun y =>
      Real.log ((L.φ σ).nsq (secVal p σ u) (PtsOver.map i rfl _ y)) / 2) ∧
    h (i (genericPoint Z)) = ∑ᶠ z, ((divOfSec (L.restr i).isLB _ hu).mult z : ℝ) * h (i z) -
      ∑ᶠ σ, ((L.restr i).φ σ).chernInt e (ptsIn _ σ (nonzeroLocus (_root_.GlobalTheory.secPull u i))) fun y =>
        Real.log ((L.φ σ).nsq (secVal p σ u) (PtsOver.map i rfl _ y)) / 2 := by sorry
