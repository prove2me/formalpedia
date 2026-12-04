-- Prove2me | Theorems.hex_bb.hex_96.Thm_Formalism_L2_Col_Dat_Ok_rowsNonzero
-- name    : Formalism.L2.Col.Dat.Ok.rowsNonzero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:48:27.184016+00:00
-- url     : https://prove2.me/theorems/bb96fc82-b58c-5b09-834a-5b48e24d2424
-- title:
--   Ok: rows Nonzero
-- statement:
--   The Ok construction uses the rows Nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L369-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L369-L372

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
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem Formalism.L2.Col.Dat.Ok.rowsNonzero {D : Dat} (hD : D.Ok) (sel : HeightOneSpectrum (𝓞 D.X.F) → HeightOneSpectrum (𝓞 D.X.E)) {S : Set ℕ}
    (mu : Tup D.X.F D.X.E D.X.K S) (hξ : XiSign D.Pr sel (mu : Chr D.X.F D.X.E D.X.K))
    (P : LevFam D.X.E D.X.K D.R.r D.Pr.vGs) (hP : ∀ w, (P w).H ≤ HU _ D.R.r) : RowsNonzero D.W D.Ch sel mu P := by sorry
