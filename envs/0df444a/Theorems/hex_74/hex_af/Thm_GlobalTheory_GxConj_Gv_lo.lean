-- Prove2me | Theorems.hex_74.hex_af.Thm_GlobalTheory_GxConj_Gv_lo
-- name    : GlobalTheory.GxConj.Gv_lo
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:04:02.427913+00:00
-- url     : https://prove2.me/theorems/74af328f-a4ca-5e7c-8b44-213b596b04bb
-- title:
--   Gx Conj: Gv lo
-- statement:
--   The Gx Conj construction uses the Gv lo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GxDoubleCoset.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GxDoubleCoset.lean#L70-L73

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_b6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GxDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ComplexConjugate ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
noncomputable section
open GlobalTheory GlobalTheory.GxConj
variable {r n : ℕ}

theorem GlobalTheory.GxConj.Gv_lo (T T' : ℝ) (Z P Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (hP : LoUni P) (hQ : LoUni Q) :
    Formalism.L2.SG.RealObj.Gv T T' (P * Z * Qᵀ) = Formalism.L2.SG.RealObj.Gv T T' Z := by sorry
