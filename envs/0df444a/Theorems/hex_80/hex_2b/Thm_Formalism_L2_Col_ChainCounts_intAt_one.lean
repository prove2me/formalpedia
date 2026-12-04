-- Prove2me | Theorems.hex_80.hex_2b.Thm_Formalism_L2_Col_ChainCounts_intAt_one
-- name    : Formalism.L2.Col.ChainCounts.intAt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:14:26.694165+00:00
-- url     : https://prove2.me/theorems/802ba6b2-3663-51cc-a5e1-c80c1fdf08fb
-- title:
--   Chain Counts: int At one
-- statement:
--   The Chain Counts construction uses the int At one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L31-L32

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

theorem Formalism.L2.Col.ChainCounts.intAt_one (P : HeightOneSpectrum (𝓞 E)) : IntAt P (1 : E) := by sorry
