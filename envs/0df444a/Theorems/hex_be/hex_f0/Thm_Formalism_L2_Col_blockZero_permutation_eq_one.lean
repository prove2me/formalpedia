-- Prove2me | Theorems.hex_be.hex_f0.Thm_Formalism_L2_Col_blockZero_permutation_eq_one
-- name    : Formalism.L2.Col.blockZero_permutation_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:50:58.757302+00:00
-- url     : https://prove2.me/theorems/bef05f4e-f5ed-5c50-a8c3-7ea90d0f3fd2
-- title:
--   Col: block Zero permutation eq one
-- statement:
--   The Col construction uses the block Zero permutation eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L50-L60

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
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
variable {n : ℕ}

theorem Formalism.L2.Col.blockZero_permutation_eq_one {κ : Type} [CommRing κ] {r : ℕ} (h : r ≤ n) (bl : List ℕ) (s : Equiv.Perm (Fin n))
    (hfix : ∀ b : Fin n, b.val < r → s b = b) (hM : permGL κ s ∈ blockUT n κ r bl) :
    blk0 n κ h bl ⟨permGL κ s, hM⟩ = 1 := by sorry
