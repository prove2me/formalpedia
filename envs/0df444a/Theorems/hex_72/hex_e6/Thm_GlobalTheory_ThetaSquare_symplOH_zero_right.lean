-- Prove2me | Theorems.hex_72.hex_e6.Thm_GlobalTheory_ThetaSquare_symplOH_zero_right
-- name    : GlobalTheory.ThetaSquare.symplOH_zero_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:33:47.87262+00:00
-- url     : https://prove2.me/theorems/72e6d732-8980-5747-a7f7-9dc46e0e1394
-- title:
--   Theta Square: sympl OH zero right
-- statement:
--   The Theta Square construction uses the sympl OH zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaSquareIntegrable.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaSquareIntegrable.lean#L27-L30

import Mathlib
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Theorems.hex_93.hex_b0.Thm_GlobalTheory_FinTranslate_symplOH_zero_right
import Theorems.hex_67.hex_9a.Thm_GlobalTheory_WeilVacMove_symplOH_zero_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Ker (ipO)
open GlobalTheory.OrientedHeis GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open scoped TensorProduct ComplexConjugate
open GlobalTheory GlobalTheory.ThetaSquare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}

theorem GlobalTheory.ThetaSquare.symplOH_zero_right (w : WO V W) : symplOH V W w 0 = 0 := by sorry
