-- Prove2me | Theorems.hex_c5.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_ringKrullDim_ker_segreConeMap_226e5b2b5ff0
-- name    : P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_ringKrullDim_ker_segreConeMap_226e5b2b5ff0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:00:18.952334+00:00
-- url     : https://prove2.me/theorems/c5a9af8b-ac4d-4cf1-96a2-45fc74bfc520
-- title:
--   P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem ring Krull Dim ker segre Cone Map 226e5b2b5ff0: P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem ring Krull Dim ker segre Cone Map 22
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem ring Krull Dim ker segre Cone Map 226e5b2b5ff0 construction uses the P2 M Ground Theory Heights  Heights Pts Chart Den Not Mem ring Krull Dim ker segre Cone Map 226e5b2b5ff0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L92-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsChartDenNotMem.lean#L92-L223

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsChartDenNotMem
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
set_option maxHeartbeats 1000000

theorem P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_ringKrullDim_ker_segreConeMap_226e5b2b5ff0 (J : Ideal (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ)) [J.IsPrime]
    (i : (k : K) → ι k)
    (h1 : ∀ k, (X (PtsSegreChart.coordEquiv ⟨k, i k⟩) - 1 : MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ) ∈ J)
    (d : ℕ) (hd : ringKrullDim (MvPolynomial (Fin (Fintype.card (Σ k, ι k))) ℂ ⧸ J) = (d : WithBot ℕ∞)) :
    ringKrullDim (MvPolynomial ((k : K) → ι k) ℂ ⧸ RingHom.ker (segreConeMap J)) =
      ((d + 1 : ℕ) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsChartDenNotMem».«ringKrullDim_ker_segreConeMap» := P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_ringKrullDim_ker_segreConeMap_226e5b2b5ff0
