-- Prove2me | Theorems.hex_cb.hex_c8.Thm_GlobalTheory_BKGal_PhiFix_frob_actB
-- name    : GlobalTheory.BKGal.PhiFix.frob_actB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:16:23.830985+00:00
-- url     : https://prove2.me/theorems/cbc8fd06-c2dc-5562-b521-afc16d35eefb
-- title:
--   Phi Fix: frob act B
-- statement:
--   The Phi Fix construction uses the frob act B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisCoboundaryFrobeniusFixed.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisCoboundaryFrobeniusFixed.lean#L21-L36

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_b1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBcrisComparisonFrobeniusNaturalityStatement
import Definitions.hex_f1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyMemRangeOfInvariantVectorStatement
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InclLSmulCoord
import Definitions.hex_ad.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceOfFinitePadicIntUnitBallStatement
import Definitions.hex_18.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiSubSubMemXiOfMonodromyEqStatement
import Definitions.hex_79.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiMemInvertedLatticeStatement
import Definitions.hex_70.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiMemInvertedPrimeLatticeOfMemEisensteinInvariaStatement
import Definitions.hex_70.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorBcrisValueFrobeniusOfInverseEisensteinTwisStatement
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisCoboundaryFrobeniusFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.PhiFix

theorem GlobalTheory.BKGal.PhiFix.frob_actB {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [NormedField K]
    [Algebra O K] [NormedAlgebra ℚ_[l] K] (T : LocLat (Gl l) ℚ_[l] K O) (g : Gl l) (x : TW (OB l O) T) :
    TWmap (frobOB l O) T (actB (sQ l) T g x) = actB (sQ l) T g (TWmap (frobOB l O) T x) := by sorry
