-- Prove2me | Theorems.hex_7c.hex_66.Thm_GlobalTheory_VolumeUnfolding_unfoldAt
-- name    : GlobalTheory.VolumeUnfolding.unfoldAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:36:37.783331+00:00
-- url     : https://prove2.me/theorems/7c6660ae-8ce6-43bd-a0e1-4e7965771696
-- title:
--   Volume Unfolding: unfold At
-- statement:
--   The Volume Unfolding construction uses the unfold At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryUnfoldingVolumeVectorStabilizer.lean#L150-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryUnfoldingVolumeVectorStabilizer.lean#L150-L267

import Mathlib
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_a9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCMFamHost
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_fb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralTsumOrbitUnfoldStatement
import Definitions.hex_6d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbeddingStatement
import Definitions.hex_05.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunctionStatement
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnfoldingKernelLevelSubgroupBruhatStatement
import Definitions.hex_39.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelicUnitaryComplementRangeStabiliserStatement
import Definitions.hex_6f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinPartInvSmulMemLatHatIffStabMulLevelStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatHatStabiliserIffComplementFrameRelStatement
import Definitions.hex_33.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClosedEmbeddingOfIsStabilizerEmbeddingUpqStatement
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsComplementFrameCompatibleStabilizerEmbeddiStatement
import Definitions.hex_34.hex_13.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMeasurableRealOrbitMapOfAdelicOrbitStatement
import Definitions.hex_11.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsSameLengthOneUnitaryOrbitStatement
import Definitions.hex_0c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormAndSelfDualLatticeInFrameCoordsStatement
import Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MapRestrictLatticeStabiliserMeasureEqCompactDualStatement
import Definitions.hex_b5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryUnfoldingVolumeVectorStabilizer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers GlobalTheory.Mem.Vol GlobalTheory.Mem.VolExists
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.VolumeUnfolding
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.VolumeUnfolding.unfoldAt (hT : StabTransitive) (D : D7) (W W' : HSpace D.host.E) (P Q P' Q' : ℕ)
    (hc : P' + Q' + 1 = P + Q) (hs : W.SigOK) (hPQ : ∀ τ, W.sig τ = (P, Q)) (hs' : W'.SigOK)
    (hPQ' : ∀ τ, W'.sig τ = (P', Q')) (β : D.host.F) (hβ : β = 1 ∨ β = -1) (x : W.V)
    (hx : W.hT x x = algebraMap _ _ β) (hxL : x ∈ W.L0) (ι : W'.V →ₗ[D.host.E] W.V)
    (hι : HSpace.IsIsomEmb W' W ι) (hr : LinearMap.range ι = LinearMap.ker (W.hT x))
    (hL : ∀ y, y ∈ W'.L0 ↔ ι y ∈ W.L0) : UnfoldAt D W W' P Q P' Q' (algebraMap _ _ β) x := by sorry
