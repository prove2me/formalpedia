-- Prove2me | Theorems.hex_d7.hex_a5.Thm_GlobalTheory_T_reducedMatrix_of_actsAs_degree_one_prime_frame
-- name    : GlobalTheory.T.reducedMatrix_of_actsAs_degree_one_prime_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:35:50.564495+00:00
-- url     : https://prove2.me/theorems/d7a527a0-249b-5fbe-887f-f104e8188a55
-- title:
--   T: reduced Matrix of acts As degree one prime frame
-- statement:
--   The T construction uses the reduced Matrix of acts As degree one prime frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ReducedMatrixOfActsAsDegreeOnePrimeFrameStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ReducedMatrixOfActsAsDegreeOnePrimeFrameStatement.lean#L11-L12

import Mathlib
import Definitions.hex_28.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReducedMatrixOfActsAsDegreeOnePrimeFrame
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReducedMatrixOfActsAsDegreeOnePrimeFrameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reducedMatrix_of_actsAs_degree_one_prime_frame : ∀ (I : AutInst) (N p : ℕ) (w : IsDedekindDomain.HeightOneSpectrum (𝓞 I.E)) (fr : GlobalTheory.RowLev.PlFrame I N p w) (x : I.Gf), x ∈ I.Kset → ∀ M : Matrix (Fin N) (Fin N) (ZMod p), fr.ActsAs x M → Formalism.L2.SG.Pf.RowDictPf.RedMat0 I w p x M := by sorry
