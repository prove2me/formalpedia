-- Prove2me | Theorems.hex_69.hex_18.Thm_Formalism_L2_FormalSeriesBounds_RF_coeff_mem_of_OP
-- name    : Formalism.L2.FormalSeriesBounds.RF.coeff_mem_of_OP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T00:53:18.314957+00:00
-- url     : https://prove2.me/theorems/6918867c-8489-42fa-8144-61f317471e9d
-- title:
--   RF: coeff mem of OP
-- statement:
--   The RF construction uses the coeff mem of OP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieMemC.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieMemC.lean#L119-L123

import Definitions.hex_ba.hex_1b.Def_Formalism_LocalToGlobal_CharacterGerms_ValBlocksCChart
import Definitions.hex_58.hex_11.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneIntegral
import Definitions.hex_6d.hex_0e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF
open Formalism.IncomingBounds Formalism.L2.Pj

theorem Formalism.L2.FormalSeriesBounds.RF.coeff_mem_of_OP {C : Type} [Field C] {O : Subring C} {σ : Type} {P : MvPolynomial σ C} (h : P ∈ OP O σ)
    (m : σ →₀ ℕ) : P.coeff m ∈ O := by sorry
