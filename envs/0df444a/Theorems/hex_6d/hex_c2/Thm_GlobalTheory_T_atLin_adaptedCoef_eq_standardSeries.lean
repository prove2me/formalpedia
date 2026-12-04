-- Prove2me | Theorems.hex_6d.hex_c2.Thm_GlobalTheory_T_atLin_adaptedCoef_eq_standardSeries
-- name    : GlobalTheory.T.atLin_adaptedCoef_eq_standardSeries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:51:46.209215+00:00
-- url     : https://prove2.me/theorems/6dc264d7-3f63-5bcb-bb20-6b0e1021c448
-- title:
--   T: at Lin adapted Coef eq standard Series
-- statement:
--   The T construction uses the at Lin adapted Coef eq standard Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtLinAdaptedCoefEqStandardSeriesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtLinAdaptedCoefEqStandardSeriesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtLinAdaptedCoefEqStandardSeries
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_0b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtLinAdaptedCoefEqStandardSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.atLin_adaptedCoef_eq_standardSeries : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (N N' : ℕ) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E) (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]), atLin (Formalism.L2.Ker.adCoef lam P P') (fun j => MvPowerSeries.X j) F = stdSer D lam (fun _ => 1) P P' F := by sorry
