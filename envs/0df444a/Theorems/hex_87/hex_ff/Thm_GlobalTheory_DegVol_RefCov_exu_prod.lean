-- Prove2me | Theorems.hex_87.hex_ff.Thm_GlobalTheory_DegVol_RefCov_exu_prod
-- name    : GlobalTheory.DegVol.RefCov.exu_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:49:07.496674+00:00
-- url     : https://prove2.me/theorems/87ff3412-b019-5351-8fd0-5e7fb032f952
-- title:
--   Ref Cov: exu prod
-- statement:
--   The Ref Cov construction uses the exu prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeReferenceLatticeStabiliserBounds.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeReferenceLatticeStabiliserBounds.lean#L34-L39

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalForm
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormCongruenceLiftSmallGroup
import Definitions.hex_72.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundIpow
import Definitions.hex_d3.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundSkew
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
import Definitions.hex_8f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RefLatticeStabilizerMiddleBottomLayersStatement
import Definitions.hex_48.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueMulMemBoxTriangularLayersStatement
import Definitions.hex_b4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerFromCoordinatesProductLawStatement
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCommonStabilizerCoordinatesAtPlStatement
import Definitions.hex_76.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureCommonStabilizerCoordsBoxImageStatement
import Definitions.hex_bb.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealFrameAutomorphismUnitriangularRowsCoordsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelMatrixSkewCoordinatesRationalAutStatement
import Definitions.hex_a1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealisationMemStandardMiddleSpaceStatement
import Definitions.hex_75.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularTraceOnMiddleSpaceLiftStatement
import Definitions.hex_b5.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalSetRowsMiddleSpaceStatement
import Definitions.hex_a5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LayerCovolumeProductPowTwoSidedBoundsStatement
import Definitions.hex_4f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeReferenceLatticeStabiliserBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RefCov

theorem GlobalTheory.DegVol.RefCov.exu_prod {A B : Type} [AddCommGroup A] [AddCommGroup B] {Λ F : Set A} {Λ' F' : Set B}
    (h : ∀ a, ∃! b, b ∈ Λ ∧ b + a ∈ F) (h' : ∀ a, ∃! b, b ∈ Λ' ∧ b + a ∈ F') (a : A × B) :
    ∃! b, b ∈ Λ ×ˢ Λ' ∧ b + a ∈ F ×ˢ F' := by sorry
