-- Prove2me | Theorems.hex_9a.hex_bf.Thm_GlobalTheory_ConjRowAut_exp_conj
-- name    : GlobalTheory.ConjRowAut.exp_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:25:56.007968+00:00
-- url     : https://prove2.me/theorems/9abfe9c2-5025-58f8-a332-62572306ca16
-- title:
--   Conj Row Aut: exp conj
-- statement:
--   The Conj Row Aut construction uses the exp conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjugateIntertwinerValuesSmoothAutomorphic.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ConjugateIntertwinerValuesSmoothAutomorphic.lean#L39-L43

import Mathlib
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ThetaIdentityOfMapsAll
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_KerJoinS
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_11.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOnto
import Definitions.hex_8d.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoRep
import Definitions.hex_3d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiCongrLeftUpdate
import Definitions.hex_ce.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjIntertwinerPointValueSobolevContinuousStatement
import Definitions.hex_16.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateEvaluationMapIntertwinesRealPlacesStatement
import Definitions.hex_de.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureThird
import Definitions.hex_b8.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalFrame
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightBoundByInfinityNorm
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIdentificationRespectsRealFinite
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateIntertwinerValuesSmoothAutomorphic
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_df.Thm_PI_ET_HornW_exp_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjRowAut

theorem GlobalTheory.ConjRowAut.exp_conj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (E : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    P⁻¹ * NormedSpace.exp (t • (P * E * P⁻¹)) * P = NormedSpace.exp (t • E) := by sorry
