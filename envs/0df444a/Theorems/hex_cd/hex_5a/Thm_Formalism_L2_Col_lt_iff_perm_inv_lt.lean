-- Prove2me | Theorems.hex_cd.hex_5a.Thm_Formalism_L2_Col_lt_iff_perm_inv_lt
-- name    : Formalism.L2.Col.lt_iff_perm_inv_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:54:02.174165+00:00
-- url     : https://prove2.me/theorems/cd5a6cb6-2a7f-5567-8d0f-f60227121da6
-- title:
--   Col: lt iff perm inv lt
-- statement:
--   The Col construction uses the lt iff perm inv lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L149-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L149-L151

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable (κ : Type) [CommRing κ] {n : ℕ}
variable {κ}

theorem Formalism.L2.Col.lt_iff_perm_inv_lt {r : ℕ} {bl : List ℕ} (s : Equiv.Perm (Fin n))
    (hco : ∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) (b : Fin n) : (s⁻¹ b).val < r ↔ b.val < r := by sorry
