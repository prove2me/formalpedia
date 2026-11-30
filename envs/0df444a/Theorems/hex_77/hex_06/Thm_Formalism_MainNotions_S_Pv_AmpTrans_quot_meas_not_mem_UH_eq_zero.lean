-- Prove2me | Theorems.hex_77.hex_06.Thm_Formalism_MainNotions_S_Pv_AmpTrans_quot_meas_not_mem_UH_eq_zero
-- name    : Formalism.MainNotions.S.Pv.AmpTrans.quot_meas_not_mem_UH_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:04:37.138136+00:00
-- url     : https://prove2.me/theorems/770676dd-a6a6-5204-a5c6-f88ade854f64
-- title:
--   Amp Trans: quot meas not mem UH eq zero
-- statement:
--   The Amp Trans construction uses the quot meas not mem UH eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpTrans.lean#L16-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpTrans.lean#L16-L66

import Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_1e.hex_b1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpTrans
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Pv.AmpTrans.quot_meas_not_mem_UH_eq_zero {μG μS ν : Measure (Mt k r)} (hG : IsHaarOn (UH (Hpk k r)) μG) (hS0 : μS ≠ 0)
    (hSc : μS {x | Matrix.of x ∉ UH (Hpk k r)} = 0) (hq : IsQuotMeas μG μS ν) :
    ν {x | Matrix.of x ∉ UH (Hpk k r)} = 0 := by sorry
