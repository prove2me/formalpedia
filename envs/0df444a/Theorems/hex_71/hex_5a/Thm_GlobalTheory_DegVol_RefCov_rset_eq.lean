-- Prove2me | Theorems.hex_71.hex_5a.Thm_GlobalTheory_DegVol_RefCov_rset_eq
-- name    : GlobalTheory.DegVol.RefCov.rset_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:20:27.747661+00:00
-- url     : https://prove2.me/theorems/715a6107-881a-5e3f-a939-96c8118bd17e
-- title:
--   Ref Cov: rset eq
-- statement:
--   The Ref Cov construction uses the rset eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeReferenceLatticeStabiliserBounds.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeReferenceLatticeStabiliserBounds.lean#L66-L71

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
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} {N : NF H r} {k : ℕ} {ι : Type}
  {σ : ι → (K →+* ℂ)} {ρ : ℝ} {β : Fin r → ℕ} {Φ : ι → V → Fin (2 * r + k + 1) → ℂ} {z z' : ι → Fin (2 * r + k + 1) → ℂ}
  {g : ι → Mat k r}
omit [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.DegVol.RefCov.rset_eq (hF : ∀ v, IsFrameOf N k (σ v) ρ β (Φ v) (z v) (z' v) (g v)) (v : ι) :
    Rset k r (g v) = Set.range (crd k r N.j β) ∧ IsClosedSub k r (Rset k r (g v)) ∧ Function.Injective (crd k r N.j β) := by sorry
