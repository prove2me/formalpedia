-- Prove2me | Theorems.hex_84.hex_be.Thm_Formalism_MainNotions_BridgeLemma_schExt_mul
-- name    : Formalism.MainNotions.BridgeLemma.schExt_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:02:46.437631+00:00
-- url     : https://prove2.me/theorems/84beb157-6420-5ced-8a24-bfecf63a8ce7
-- title:
--   Bridge Lemma: sch Ext mul
-- statement:
--   The Bridge Lemma construction uses the sch Ext mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellSchur.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellSchur.lean#L32-L37

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Matrix
variable {K : Type} [Field K] {n : ℕ}

theorem Formalism.MainNotions.BridgeLemma.schExt_mul (A A' : Matrix (Fin n) (Fin n) K) (c r c' r' : Fin n → K) (d d' : K) :
    schExt A c r d * schExt A' c' r' d' =
      schExt (A * A' + vecMulVec c r') (A *ᵥ c' + d' • c) (r ᵥ* A' + d • r') (r ⬝ᵥ c' + d * d') := by sorry
