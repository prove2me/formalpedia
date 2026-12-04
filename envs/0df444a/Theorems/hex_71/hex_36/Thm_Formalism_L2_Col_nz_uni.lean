-- Prove2me | Theorems.hex_71.hex_36.Thm_Formalism_L2_Col_nz_uni
-- name    : Formalism.L2.Col.nz_uni
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:52:45.958849+00:00
-- url     : https://prove2.me/theorems/713648a7-2f3e-5e7c-a516-a82541644a40
-- title:
--   Col: nz uni
-- statement:
--   The Col construction uses the nz uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L139-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L139-L152

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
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

theorem Formalism.L2.Col.nz_uni {κ : Type} [CommRing κ] {r : ℕ} {bl : List ℕ} (s : Equiv.Perm (Fin n)) (u : Fin n → κ) (hu : ∀ b, u b ≠ 0)
    (M : GL (Fin n) κ) (hM : ∀ a b, M.1 a b = if a = s b then u b else 0) (hm : M ∈ uniUT n κ r bl) :
    (∀ b : Fin n, b.val < r → s b = b) ∧ (∀ b : Fin n, b.val < r → u b = 1) ∧
      ∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val := by sorry
