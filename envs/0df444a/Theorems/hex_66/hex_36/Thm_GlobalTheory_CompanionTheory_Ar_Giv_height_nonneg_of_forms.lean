-- Prove2me | Theorems.hex_66.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Giv_height_nonneg_of_forms
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.height_nonneg_of_forms
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:21:04.184314+00:00
-- url     : https://prove2.me/theorems/6636c487-347f-585b-b6bc-2bb15e04c1ad
-- title:
--   Giv: height nonneg of forms
-- statement:
--   The Giv construction uses the height nonneg of forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightsNonnegOfIntersectionSystem.lean#L96-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightsNonnegOfIntersectionSystem.lean#L96-L149

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_4f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionPointHeight
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Definitions.hex_00.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightsNonnegOfIntersectionSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology NumberField
open GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Giv.height_nonneg_of_forms {II : IntersectionSystem} (hII : IsIntersectionSystem II)
    {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ : ℕ} {s : Ω} {W : Ideal (MRing ι)}
    (hW : IsArithVar W 1) (hPW : mCoordIdeal y ≤ W) (hA : IsSmoothHerm A) (hτ : 1 ≤ τ)
    (hs : s ∈ chartLatNm y A.a τ) (hsmall : IsSmallH (mCoordIdeal y) y A τ s)
    {G H : MRing ι} {dg dh : K → ℕ} (hG : IsMultiHomog G dg) (hH : IsMultiHomog H dh)
    (hdeg : ∀ k, (dg k : ℤ) = dh k + τ * A.a k) (hGH : aeval y G = s * aeval y H)
    (hGW : G ∉ W) (hHW : H ∉ W) : 0 ≤ II K ι W 1 ![A] := by sorry
