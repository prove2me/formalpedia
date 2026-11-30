-- Prove2me | Theorems.hex_c4.hex_da.Thm_Formalism_MainNotions_S_Pv_AmpTrans_norm_psi
-- name    : Formalism.MainNotions.S.Pv.AmpTrans.norm_psi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:57:19.280999+00:00
-- url     : https://prove2.me/theorems/c4da1250-039e-42c6-a305-9e7d40fd8c9e
-- title:
--   Amp Trans: norm psi
-- statement:
--   The Amp Trans construction uses the norm psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpTrans.lean#L136-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/AmpTrans.lean#L136-L140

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

theorem Formalism.MainNotions.S.Pv.AmpTrans.norm_psi (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    ‖psi k r z c g‖ = 1 := by sorry
