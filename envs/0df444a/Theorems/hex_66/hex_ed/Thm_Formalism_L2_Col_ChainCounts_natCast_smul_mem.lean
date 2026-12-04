-- Prove2me | Theorems.hex_66.hex_ed.Thm_Formalism_L2_Col_ChainCounts_natCast_smul_mem
-- name    : Formalism.L2.Col.ChainCounts.natCast_smul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:15:47.923886+00:00
-- url     : https://prove2.me/theorems/66ed0df9-738b-525c-a46c-30f19b325d1b
-- title:
--   Chain Counts: nat Cast smul mem
-- statement:
--   The Chain Counts construction uses the nat Cast smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L72-L75

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Col.ChainCounts.natCast_smul_mem {n : ℕ} (M : Submodule (𝓞 E) (Sp E n)) (k : ℕ) {w : Sp E n} (h : w ∈ M) :
    ((k : ℕ) : E) • w ∈ M := by sorry
