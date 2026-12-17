-- Prove2me | Theorems.hex_ae.hex_8a.Thm_GlobalTheory_VacTriv_one_intG
-- name    : GlobalTheory.VacTriv.one_intG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:39:30.460586+00:00
-- url     : https://prove2.me/theorems/ae8a7a15-7dbe-5722-85b5-f05fc301e1b2
-- title:
--   Vac Triv: one int G
-- statement:
--   The Vac Triv construction uses the one int G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MovedVacuumConstantTrivialFinitePairs.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MovedVacuumConstantTrivialFinitePairs.lean#L37-L42

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsGaussianSmulConstUniqueStatement
import Definitions.hex_f5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorNormalisingVectorNeZeroStatement
import Definitions.hex_43.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfIsFiniteAdelicPointSameStatement
import Definitions.hex_f1.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAdelicPointOfUnitaryGroupMulStatement
import Definitions.hex_f2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAdelicPointOfUnitaryGroupOneStatement
import Definitions.hex_e3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterEqOneSplitInertStatement
import Definitions.hex_24.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedVacuumConstantTrivialFinitePairs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacTriv

theorem GlobalTheory.VacTriv.one_intG {D : D7} {N : ℕ} : Formalism.MainNotions.StandardLatticesGL3.IntG D (1 : GL (Fin N) (Formalism.MainNotions.StandardLatticesGL3.AE D)) := by sorry
