-- Prove2me | Theorems.hex_c2.hex_5f.Thm_Formalism_L2_Col_sl_mem_HJsym_iff
-- name    : Formalism.L2.Col.sl_mem_HJsym_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:19:08.619394+00:00
-- url     : https://prove2.me/theorems/c25f59f3-2891-527a-8701-3beb1836f9d0
-- title:
--   Col: sl mem HJsym iff
-- statement:
--   The Col construction uses the sl mem HJsym iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L82-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L82-L158

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ]

theorem Formalism.L2.Col.sl_mem_HJsym_iff {n r k t j rS : ℕ} (h : r ≤ n) (hkr : k + rS ≤ r) (ht : 0 < t) (hn : n ≤ r + j * t)
    (M : GL (Fin n) κ) :
    M ∈ HJsym κ n k r t j rS h ↔ (∀ P : Fin n, P.val < r → (M : Matrix (Fin n) (Fin n) κ) P P = 1) ∧
      ∀ P P' : Fin n, P ≠ P' → (M : Matrix (Fin n) (Fin n) κ) P P' ≠ 0 → slAllowY k rS r t P.val P'.val := by sorry
