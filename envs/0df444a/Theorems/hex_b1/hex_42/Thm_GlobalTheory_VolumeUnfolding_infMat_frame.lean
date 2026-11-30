-- Prove2me | Theorems.hex_b1.hex_42.Thm_GlobalTheory_VolumeUnfolding_infMat_frame
-- name    : GlobalTheory.VolumeUnfolding.infMat_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:20:58.888559+00:00
-- url     : https://prove2.me/theorems/b1429739-6ab8-5c47-878f-f7adc6c0413c
-- title:
--   Volume Unfolding: inf Mat frame
-- statement:
--   The Volume Unfolding construction uses the inf Mat frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryUnfoldingVolumeVectorStabilizer.lean#L103-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryUnfoldingVolumeVectorStabilizer.lean#L103-L109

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {τ : E →+* ℂ} {θ : Ainf F ⊗[F] E →+* ℂ}
omit [NumberField E]

theorem GlobalTheory.VolumeUnfolding.infMat_frame (hθ : IsInfEmb τ θ) {M M' : ℕ} {J : Matrix (Fin M) (Fin M) E} {J' : Matrix (Fin M') (Fin M') E}
    {B : Matrix (Fin M) (Fin M') E} {g : HA (AF F) σ J} {g' : HA (AF F) σ J'} (hg : FrameRel J J' B g g') :
    infMat σ J θ g * B.map τ = B.map τ * infMat σ J' θ g' := by sorry
