-- Prove2me | Theorems.hex_63.hex_cc.Thm_Formalism_L2_Col_detChar_diagEmb
-- name    : Formalism.L2.Col.detChar_diagEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:26:38.802064+00:00
-- url     : https://prove2.me/theorems/63ccb042-aef2-5a0e-b13e-ef009ab9369a
-- title:
--   Col: det Char diag Emb
-- statement:
--   The Col construction uses the det Char diag Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L396-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L396-L401

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_39.hex_97.Thm_Formalism_L2_Col_diagEmb_mem_blockUT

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
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}

theorem Formalism.L2.Col.detChar_diagEmb (h : r ≤ n) (bl : List ℕ) (χ : ℕ → κˣ →* Kˣ) (g : GL (Fin r) κ) :
    detChar χ n r bl ⟨diagEmb κ h g, diagEmb_mem_blockUT h bl g⟩ = 1 := by sorry
