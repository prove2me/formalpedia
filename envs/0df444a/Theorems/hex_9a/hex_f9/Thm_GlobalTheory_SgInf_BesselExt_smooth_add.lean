-- Prove2me | Theorems.hex_9a.hex_f9.Thm_GlobalTheory_SgInf_BesselExt_smooth_add
-- name    : GlobalTheory.SgInf.BesselExt.smooth_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:54:14.771117+00:00
-- url     : https://prove2.me/theorems/9af9e7cc-28f1-570a-af84-07f88d6a8899
-- title:
--   Bessel Ext: smooth add
-- statement:
--   The Bessel Ext construction uses the smooth add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousBesselMapSmoothVectors.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousBesselMapSmoothVectors.lean#L32-L43

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_2e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnimodularBesselModelUnitaryGroupStatement
import Definitions.hex_0c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMatrixCoeffExtendsBoundedEquivariantStatement
import Definitions.hex_f7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BoundedEquivariantMapSmoothContinuousSeminormBouStatement
import Definitions.hex_20.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelEqOnOfContinuousOnAeEqStatement
import Definitions.hex_09.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousBesselMapSmoothVectors
import Theorems.hex_52.hex_01.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_smooth_add
import Theorems.hex_22.hex_7e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.BesselExt
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.SgInf.BesselExt.smooth_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Mat k r → (H →L[ℂ] H)} {u u' : H} (hu : IsSmoothVec σ u) (hu' : IsSmoothVec σ u') :
    IsSmoothVec σ (u + u') := by sorry
