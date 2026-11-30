-- Prove2me | Theorems.hex_b3.hex_17.Thm_Formalism_MainNotions_BridgeLemma_sch_ptMat_snoc
-- name    : Formalism.MainNotions.BridgeLemma.sch_ptMat_snoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:04:40.986226+00:00
-- url     : https://prove2.me/theorems/b317e7f3-6c94-43e2-88b8-5bec47f84272
-- title:
--   Bridge Lemma: sch pt Mat snoc
-- statement:
--   The Bridge Lemma construction uses the sch pt Mat snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellSchur.lean#L97-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellSchur.lean#L97-L116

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

theorem Formalism.MainNotions.BridgeLemma.sch_ptMat_snoc {K : Type} [Field K] {n : ℕ} (p : Point K n) (δ : K) (hδ : δ ≠ 0) :
    ptMat (schSnoc p δ hδ) = schExt (ptMat p) 0 0 δ := by sorry
