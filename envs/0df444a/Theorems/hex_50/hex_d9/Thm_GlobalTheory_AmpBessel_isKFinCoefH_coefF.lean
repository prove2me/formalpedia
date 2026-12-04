-- Prove2me | Theorems.hex_50.hex_d9.Thm_GlobalTheory_AmpBessel_isKFinCoefH_coefF
-- name    : GlobalTheory.AmpBessel.isKFinCoefH_coefF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:23:02.441984+00:00
-- url     : https://prove2.me/theorems/50d9edd0-feca-5415-a893-9b12a3fac69e
-- title:
--   Amp Bessel: is KFin Coef H coef F
-- statement:
--   The Amp Bessel construction uses the is KFin Coef H coef F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableRootCoords.lean#L280-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableRootCoords.lean#L280-L292

import Mathlib
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Definitions.hex_6f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRootHaar
import Definitions.hex_b9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoicesStatement
import Definitions.hex_70.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UniformBesselConstant
import Definitions.hex_ce.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockProjectionBessel
import Definitions.hex_e6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DegreeNearParameterBound
import Definitions.hex_d5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplifierOfHypothesesStatement
import Definitions.hex_5b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellConvStatement
import Definitions.hex_7c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableRootCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.AmpBessel
variable {k r : ℕ}
open BranchingSupport GlobalTheory.CellAmp Formalism.FourierDecayAlt.P

theorem GlobalTheory.AmpBessel.isKFinCoefH_coefF (L : LocBessel k r) {v v' : L.Hs} (hv : IsKFinHpk (k := k) (r := r) L.σ v)
    (hv' : IsKFinHpk (k := k) (r := r) L.σ v') (ξ : L.Wp) (ξ' : L.Wq) : IsKFinCoefH L.σ (coefF L v v' ξ ξ') := by sorry
