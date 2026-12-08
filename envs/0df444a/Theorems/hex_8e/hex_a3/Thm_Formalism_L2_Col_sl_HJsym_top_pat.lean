-- Prove2me | Theorems.hex_8e.hex_a3.Thm_Formalism_L2_Col_sl_HJsym_top_pat
-- name    : Formalism.L2.Col.sl_HJsym_top_pat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:18:54.032186+00:00
-- url     : https://prove2.me/theorems/8ea3018c-ed19-528c-b332-d6fac15d7ea5
-- title:
--   Col: sl HJsym top pat
-- statement:
--   The Col construction uses the sl HJsym top pat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L276-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L276-L298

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

theorem Formalism.L2.Col.sl_HJsym_top_pat {N k j t rS r : ℕ} (h : r ≤ N) (hr : r = k + j) (hNd : N = k + j + j * t) (hc : j = 2 * rS + 1)
    (ht : 0 < t) (M : GL (Fin N) κ) : M ∈ HJsym κ N k r t j rS h ↔ ocbXPat k rS j t M := by sorry
