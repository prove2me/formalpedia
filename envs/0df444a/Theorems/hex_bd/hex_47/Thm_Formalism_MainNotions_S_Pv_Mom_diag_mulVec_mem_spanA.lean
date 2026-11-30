-- Prove2me | Theorems.hex_bd.hex_47.Thm_Formalism_MainNotions_S_Pv_Mom_diag_mulVec_mem_spanA
-- name    : Formalism.MainNotions.S.Pv.Mom.diag_mulVec_mem_spanA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:40:20.498287+00:00
-- url     : https://prove2.me/theorems/bd47dfbb-8a1b-5b65-b97c-cdbb2eec329b
-- title:
--   Mom: diag mul Vec mem span A
-- statement:
--   The Mom construction uses the diag mul Vec mem span A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTw.lean#L191-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomTw.lean#L191-L208

import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_95.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Pv.Mom.diag_mulVec_mem_spanA (d : Fin (2 * r + k + 1) → ℂ) (a : Fin (r + 1)) {y : Fin (2 * r + k + 1) → ℂ}
    (hy : y ∈ spanA k r a) : Matrix.diagonal d *ᵥ y ∈ spanA k r a := by sorry
