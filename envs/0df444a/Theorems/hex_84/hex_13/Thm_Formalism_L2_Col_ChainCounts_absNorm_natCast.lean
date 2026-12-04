-- Prove2me | Theorems.hex_84.hex_13.Thm_Formalism_L2_Col_ChainCounts_absNorm_natCast
-- name    : Formalism.L2.Col.ChainCounts.absNorm_natCast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:17:42.268034+00:00
-- url     : https://prove2.me/theorems/8413d609-7707-5dc2-99a8-736b0c82ef2a
-- title:
--   Chain Counts: abs Norm nat Cast
-- statement:
--   The Chain Counts construction uses the abs Norm nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L612-L616
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L612-L616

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
open Classical
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.ChainCounts.absNorm_natCast (hX : X.Ok) (g : ℕ) : Ideal.absNorm (Ideal.span {((g : ℕ) : 𝓞 X.E)}) = g ^ (2 * X.f) := by sorry
