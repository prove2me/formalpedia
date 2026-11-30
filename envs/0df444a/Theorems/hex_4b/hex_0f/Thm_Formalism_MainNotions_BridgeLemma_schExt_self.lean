-- Prove2me | Theorems.hex_4b.hex_0f.Thm_Formalism_MainNotions_BridgeLemma_schExt_self
-- name    : Formalism.MainNotions.BridgeLemma.schExt_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:06:05.012755+00:00
-- url     : https://prove2.me/theorems/4b0f8777-7c75-469f-85bf-dc5480c74706
-- title:
--   Bridge Lemma: sch Ext self
-- statement:
--   The Bridge Lemma construction uses the sch Ext self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellSchur.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellSchur.lean#L26-L30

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

theorem Formalism.MainNotions.BridgeLemma.schExt_self (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    M = schExt (M.submatrix Fin.castSucc Fin.castSucc) (fun i => M i.castSucc (Fin.last n))
      (fun j => M (Fin.last n) j.castSucc) (M (Fin.last n) (Fin.last n)) := by sorry
