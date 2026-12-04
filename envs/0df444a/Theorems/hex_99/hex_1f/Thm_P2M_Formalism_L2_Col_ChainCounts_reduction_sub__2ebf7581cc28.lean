-- Prove2me | Theorems.hex_99.hex_1f.Thm_P2M_Formalism_L2_Col_ChainCounts_reduction_sub__2ebf7581cc28
-- name    : P2M_Formalism_L2_Col_ChainCounts_reduction_sub__2ebf7581cc28
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:05.773509+00:00
-- url     : https://prove2.me/theorems/991f72ba-79db-558e-b55c-fab2f8020f8c
-- title:
--   P2 M Formalism L2 Col Chain Counts reduction sub  2ebf7581cc28: P2 M Formalism L2 Col Chain Counts reduction sub  2ebf7581cc28
-- statement:
--   The P2 M Formalism L2 Col Chain Counts reduction sub  2ebf7581cc28 construction uses the P2 M Formalism L2 Col Chain Counts reduction sub  2ebf7581cc28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L52-L56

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

theorem P2M_Formalism_L2_Col_ChainCounts_reduction_sub__2ebf7581cc28 {P : HeightOneSpectrum (𝓞 E)} {a b : E} (ha : IntAt P a) (hb : IntAt P b) :
    redP P (a - b) = redP P a - redP P b := by sorry

alias «Formalism».«L2».«Col».«ChainCounts».«reduction_sub'» := P2M_Formalism_L2_Col_ChainCounts_reduction_sub__2ebf7581cc28
