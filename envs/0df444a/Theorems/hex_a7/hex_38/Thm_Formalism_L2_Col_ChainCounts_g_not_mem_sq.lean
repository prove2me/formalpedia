-- Prove2me | Theorems.hex_a7.hex_38.Thm_Formalism_L2_Col_ChainCounts_g_not_mem_sq
-- name    : Formalism.L2.Col.ChainCounts.g_not_mem_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:18:18.798678+00:00
-- url     : https://prove2.me/theorems/a7386613-e550-5a70-a8f0-93daaea54d23
-- title:
--   Chain Counts: g not mem sq
-- statement:
--   The Chain Counts construction uses the g not mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L618-L713
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/ChainCounts.lean#L618-L713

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

theorem Formalism.L2.Col.ChainCounts.g_not_mem_sq (hX : X.Ok) (hPr : Pr.Ok) (i : Fin 2) {P0 : HeightOneSpectrum (𝓞 X.E)} (hP0 : P0 ∈ Pr.vG i) :
    ((Pr.g i : ℕ) : 𝓞 X.E) ∉ P0.asIdeal ^ 2 := by sorry
