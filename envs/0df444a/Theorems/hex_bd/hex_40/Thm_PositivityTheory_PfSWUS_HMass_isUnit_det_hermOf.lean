-- Prove2me | Theorems.hex_bd.hex_40.Thm_PositivityTheory_PfSWUS_HMass_isUnit_det_hermOf
-- name    : PositivityTheory.PfSWUS.HMass.isUnit_det_hermOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:44:44.441869+00:00
-- url     : https://prove2.me/theorems/bd40fbb3-b10c-5f4f-8b89-4487806ff991
-- title:
--   HMass: is Unit det herm Of
-- statement:
--   The HMass construction uses the is Unit det herm Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/LowRankSiegelDensities/Reduce.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/LowRankSiegelDensities/Reduce.lean#L31-L36

import Definitions.hex_5b.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_LocFinE
import Definitions.hex_dc.hex_5d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_NDDefs
import Definitions.hex_d4.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_EulerS
import Definitions.hex_f1.hex_5e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelDensitiesOfHermitianForm
import Definitions.hex_5f.hex_a0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_Reduce
import Theorems.hex_28.hex_f8.Thm_PI_VolStabS_isUnit_det_hermOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont
open scoped TensorProduct
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.HMass
open GlobalTheory.CompanionTheory.SW Topology
open scoped ENNReal NNReal Matrix

theorem PositivityTheory.PfSWUS.HMass.isUnit_det_hermOf {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) {n : ℕ} (T : Matrix (Fin n) (Fin n) E) (hT : ∀ a b, σ (T b a) = T a b) (hd : T.det ≠ 0) :
    IsUnit ((hermOf R σ T hT : HermR R σ n) : Matrix (Fin n) (Fin n) (R ⊗[F] E)).det := by sorry
