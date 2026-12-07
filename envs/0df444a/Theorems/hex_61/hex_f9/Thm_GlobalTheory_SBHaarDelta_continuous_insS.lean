-- Prove2me | Theorems.hex_61.hex_f9.Thm_GlobalTheory_SBHaarDelta_continuous_insS
-- name    : GlobalTheory.SBHaarDelta.continuous_insS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:02:56.192319+00:00
-- url     : https://prove2.me/theorems/61f97b0e-159a-578e-b9cb-e84038083c73
-- title:
--   SBHaar Delta: continuous ins S
-- statement:
--   The SBHaar Delta construction uses the continuous ins S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean#L233-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean#L233-L237

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_08.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetEqSumIndicatorOfPeriodic
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
open GlobalTheory GlobalTheory.SBHaarDelta
open scoped Topology
variable {R : Type} {a b : ℕ}

theorem GlobalTheory.SBHaarDelta.continuous_insS [Zero R] [TopologicalSpace R] :
    Continuous fun p : (Fin (a + (b + 2)) → R) × (Fin b → R) => insS (0 : Matrix (Fin b) (Fin (a + b)) R) p.1 p.2 0 := by sorry
