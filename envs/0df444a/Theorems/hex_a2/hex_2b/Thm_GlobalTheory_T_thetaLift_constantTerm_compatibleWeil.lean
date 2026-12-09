-- Prove2me | Theorems.hex_a2.hex_2b.Thm_GlobalTheory_T_thetaLift_constantTerm_compatibleWeil
-- name    : GlobalTheory.T.thetaLift_constantTerm_compatibleWeil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:41:56.167995+00:00
-- url     : https://prove2.me/theorems/a22b4f61-cbe5-5e40-9bb1-8a11d286d9e0
-- title:
--   T: theta Lift constant Term compatible Weil
-- statement:
--   The T construction uses the theta Lift constant Term compatible Weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftConstantTermCompatibleWeilStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftConstantTermCompatibleWeilStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f9.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftConstantTermCompatibleWeil
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_ac.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftConstantTermCompatibleWeilStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaLift_constantTerm_compatibleWeil : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.TowerConstTermOfCompatible D := by sorry
