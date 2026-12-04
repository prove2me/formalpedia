-- Prove2me | Theorems.hex_6d.hex_e9.Thm_Formalism_L2_Col_rf_diagEmb_mem_HK
-- name    : Formalism.L2.Col.rf_diagEmb_mem_HK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:49:00.076284+00:00
-- url     : https://prove2.me/theorems/6de97fd9-3793-56b4-8b9e-0d01c49f8bdb
-- title:
--   Col: rf diag Emb mem HK
-- statement:
--   The Col construction uses the rf diag Emb mem HK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsSum.lean#L186-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsSum.lean#L186-L191

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_16.hex_19.Def_Formalism_LocalToGlobal_Columns_RowFormsSum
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

theorem Formalism.L2.Col.rf_diagEmb_mem_HK {κ : Type} [CommRing κ] {n r : ℕ} (h : r ≤ n) (bl : List ℕ) (g : GL (Fin r) κ)
    (hg : diagEmb κ h g ∈ HK n κ r bl) : g = 1 := by sorry
