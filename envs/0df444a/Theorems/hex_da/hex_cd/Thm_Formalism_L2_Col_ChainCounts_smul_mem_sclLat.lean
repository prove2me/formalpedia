-- Prove2me | Theorems.hex_da.hex_cd.Thm_Formalism_L2_Col_ChainCounts_smul_mem_sclLat
-- name    : Formalism.L2.Col.ChainCounts.smul_mem_sclLat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:15:58.104105+00:00
-- url     : https://prove2.me/theorems/dacdaab8-d06e-53f5-ba6a-e6f5fe46bc70
-- title:
--   Chain Counts: smul mem scl Lat
-- statement:
--   The Chain Counts construction uses the smul mem scl Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L152-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L152-L159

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.ChainCounts.smul_mem_sclLat {P : HeightOneSpectrum (𝓞 E)} {q N : ℕ} {e : ℕ → ℤ} {a : E} (ha : IntAt P a) {v : Sp E N}
    (hv : v ∈ LocE.sclLat P q N e) : a • v ∈ LocE.sclLat P q N e := by sorry
