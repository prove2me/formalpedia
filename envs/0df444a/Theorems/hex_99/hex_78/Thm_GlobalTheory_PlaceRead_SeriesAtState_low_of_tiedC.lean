-- Prove2me | Theorems.hex_99.hex_78.Thm_GlobalTheory_PlaceRead_SeriesAtState_low_of_tiedC
-- name    : GlobalTheory.PlaceRead.SeriesAtState.low_of_tiedC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T17:02:05.720783+00:00
-- url     : https://prove2.me/theorems/9978b80a-1583-5205-9c44-783d012aa5ad
-- title:
--   Series At State: low of tied C
-- statement:
--   The Series At State construction uses the low of tied C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalRowSeries.lean#L19-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalRowSeries.lean#L19-L65

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AuxiliaryPrimeNeTypePrime
import Definitions.hex_09.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistOfCuspParams
import Definitions.hex_d7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesRationalityAndCoefficientBoundStatement
import Definitions.hex_ef.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesCharacterInverseStatement
import Definitions.hex_e5.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalHeckeOperatorsAdelicReading
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SXdAll
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyDefiniteSpacesStandardAndLarge
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_29.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalRowSeries
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.PlaceRead GlobalTheory.PlaceRead.SeriesAtState

theorem GlobalTheory.PlaceRead.SeriesAtState.low_of_tiedC {D : D7} {Fr : TwFrameC D} (h : TwistFrameLowIndexCompatibility D Fr (lowAll D)) (i) (P : PlE D.host)
    (hP : ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK * (D.host.g 0 * D.host.g 1 * D.host.pde * D.host.pde') : ℕ) :
      𝓞 D.host.E) ∈ P.asIdeal) : P ∈ D.ntw.S0 i := by sorry
