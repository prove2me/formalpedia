-- Prove2me | Theorems.hex_c2.hex_9c.Thm_GlobalTheory_KerJ_CharVal_psi_int
-- name    : GlobalTheory.KerJ.CharVal.psi_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:53:56.974145+00:00
-- url     : https://prove2.me/theorems/c29cc210-2aec-5448-9ead-8ebdb7c16657
-- title:
--   Char Val: psi int
-- statement:
--   The Char Val construction uses the psi int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NrmIdNonneg.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NrmIdNonneg.lean#L103-L104

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_5b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NrmIdNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.CharVal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta NumberField
variable {E : Type} [Field E] [NumberField E] {K : Type} [NormedField K] [IsUltrametricDist K] (ψ : E →+* K)

theorem GlobalTheory.KerJ.CharVal.psi_int (a : 𝓞 E) : ‖ψ (a : E)‖ ≤ 1 := by sorry
