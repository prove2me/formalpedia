-- Prove2me | Theorems.hex_a2.hex_98.Thm_GlobalTheory_AmpBessel_amp_at_root
-- name    : GlobalTheory.AmpBessel.amp_at_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:24:34.957349+00:00
-- url     : https://prove2.me/theorems/a29813f7-c221-5baf-95c6-486d4e281df9
-- title:
--   Amp Bessel: amp at root
-- statement:
--   The Amp Bessel construction uses the amp at root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableRootCoords.lean#L153-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableRootCoords.lean#L153-L270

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
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions GlobalTheory.CellRed

theorem GlobalTheory.AmpBessel.amp_at_root (D : D7) τ w w' θ (W : LocW D.R.k D.R.rS) (hW : GoodW D τ w w' θ W)
    (lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W) (hA : GoodS D lam A) (hT : 0 < Tr D w) (hT' : 0 < Tr D w')
    {γ p} (hp : RelPt D W.z W.z' γ p) {θ' : ℝ} (hθ' : 0 < θ') {νR} (hν : RMeas D W γ θ' νR) :
    ∃ (g : MatKR D.R.k D.R.rS) (μR ν₀ : Measure (Mt D.R.k D.R.rS)) (ν : Measure (PairSp D.R.k D.R.rS)) (s : ℂ),
      CellData (toBessel D τ w w' θ W lam A hW hA hT hT') W.μG g (ENNReal.ofReal θ' • μR) ν₀ ν ∧
      ν₀ {x | Matrix.of x ∉ UH (Hpk D.R.k D.R.rS)} = 0 ∧
      IsPtRepO (toBessel D τ w w' θ W lam A hW hA hT hT') p g ∧
      IsRootMeas (toBessel D τ w w' θ W lam A hW hA hT hT') p g μR ∧ ‖s‖ = 1 ∧ A.J νR γ = s • A.J ν₀ g := by sorry
