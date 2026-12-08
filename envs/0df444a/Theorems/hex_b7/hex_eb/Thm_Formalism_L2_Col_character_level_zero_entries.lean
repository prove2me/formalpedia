-- Prove2me | Theorems.hex_b7.hex_eb.Thm_Formalism_L2_Col_character_level_zero_entries
-- name    : Formalism.L2.Col.character_level_zero_entries
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:17:01.143902+00:00
-- url     : https://prove2.me/theorems/b7eb6d8e-81ea-53b7-a895-ca45e48851fd
-- title:
--   Col: character level zero entries
-- statement:
--   The Col construction uses the character level zero entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L499-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L499-L514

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
variable {κ K : Type} [CommRing κ] [Field K]

theorem Formalism.L2.Col.character_level_zero_entries (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) {n k m t : ℕ} (hn : n = k) (M : ↥(HX κ n k t 0)) :
    ((lamX ψ χ n k m t 0 M : Kˣ) : K) = ocbXLam ψ χ k 0 t M.1 := by sorry
