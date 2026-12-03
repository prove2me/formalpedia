-- Prove2me | Theorems.hex_8e.hex_cd.Thm_GlobalTheory_CycTrace_norm_sub_one_le
-- name    : GlobalTheory.CycTrace.norm_sub_one_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:32:01.011563+00:00
-- url     : https://prove2.me/theorems/8ecd1594-e9d4-5d44-b125-e8122feb5c91
-- title:
--   Cyc Trace: norm sub one le
-- statement:
--   The Cyc Trace construction uses the norm sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormSubOnePowTotient.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormSubOnePowTotient.lean#L27-L32

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubOneLe
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CycTrace
open Polynomial

theorem GlobalTheory.CycTrace.norm_sub_one_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {n : ℕ} (hn : n ≠ 0) {ζ μ : K} (hζ : IsPrimitiveRoot ζ n) (hμ : μ ^ n = 1) :
    ‖μ - 1‖ ≤ ‖ζ - 1‖ := by sorry
