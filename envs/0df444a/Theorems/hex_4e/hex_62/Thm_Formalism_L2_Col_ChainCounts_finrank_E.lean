-- Prove2me | Theorems.hex_4e.hex_62.Thm_Formalism_L2_Col_ChainCounts_finrank_E
-- name    : Formalism.L2.Col.ChainCounts.finrank_E
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:14:22.433087+00:00
-- url     : https://prove2.me/theorems/4e6233df-e263-5993-a2a6-0782604cc69d
-- title:
--   Chain Counts: finrank E
-- statement:
--   The Chain Counts construction uses the finrank E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L609-L610
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L609-L610

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_6b.hex_91.Thm_Formalism_L2_Col_Fields_Ok_finrank_E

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
open Classical
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.ChainCounts.finrank_E (hX : X.Ok) : Module.finrank ℚ X.E = 2 * X.f := by sorry
