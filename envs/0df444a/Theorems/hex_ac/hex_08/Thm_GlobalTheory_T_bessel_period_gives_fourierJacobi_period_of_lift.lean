-- Prove2me | Theorems.hex_ac.hex_08.Thm_GlobalTheory_T_bessel_period_gives_fourierJacobi_period_of_lift
-- name    : GlobalTheory.T.bessel_period_gives_fourierJacobi_period_of_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:45:52.130762+00:00
-- url     : https://prove2.me/theorems/ac080ce6-d120-5877-b16e-34a20b89c2e1
-- title:
--   T: bessel period gives fourier Jacobi period of lift
-- statement:
--   The T construction uses the bessel period gives fourier Jacobi period of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodGivesFourierJacobiPeriodOfLiftStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodGivesFourierJacobiPeriodOfLiftStatement.lean#L11-L12

import Mathlib
import Definitions.hex_7c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodGivesFourierJacobiPeriodOfLift
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_51.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodGivesFourierJacobiPeriodOfLiftStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bessel_period_gives_fourierJacobi_period_of_lift : ∀ D : D7, UpFB D := by sorry
