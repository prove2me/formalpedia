-- Prove2me | Theorems.hex_70.hex_e4.Thm_GlobalTheory_DownLift_ConjHalfGen_det_topL_mapE
-- name    : GlobalTheory.DownLift.ConjHalfGen.det_topL_mapE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:52:42.06257+00:00
-- url     : https://prove2.me/theorems/70e42a18-86fb-5f9d-998a-76907d3a9313
-- title:
--   Conj Half Gen: det top L map E
-- statement:
--   The Conj Half Gen construction uses the det top L map E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanTranslatesConjugateHalfTwistPlace.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanTranslatesConjugateHalfTwistPlace.lean#L38-L40

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentPlaceChartFiniteAdelesStatement
import Definitions.hex_48.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameAdjointChartBijectiveConjugateHalfStatement
import Definitions.hex_b7.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitarySupportedAtSplitPlaceLiftStatement
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSupportedUnitaryAdjointActionStatement
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzMemSpanDatumTranslatesStatement
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatConjHalfLocallyConstantCompactSuppStatement
import Definitions.hex_30.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanTranslatesConjugateHalfTwistPlace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.ConjHalfGen

theorem GlobalTheory.DownLift.ConjHalfGen.det_topL_mapE {A B : Type} [CommRing A] [CommRing B] (f : A ≃+* B) {b a : ℕ} (k : ℕ)
    (y : Matrix (Fin b) (Fin a) A) : (topL k (y.map f)).det = f (topL k y).det := by sorry
