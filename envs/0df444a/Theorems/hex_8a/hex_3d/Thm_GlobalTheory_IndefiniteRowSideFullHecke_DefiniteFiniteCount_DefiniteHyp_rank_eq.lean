-- Prove2me | Theorems.hex_8a.hex_3d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DefiniteFiniteCount_DefiniteHyp_rank_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFiniteCount.DefiniteHyp.rank_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:06:09.039267+00:00
-- url     : https://prove2.me/theorems/8a3d1c6c-6ddf-5c1a-9914-d0f6c0dd1510
-- title:
--   Definite Hyp: rank eq
-- statement:
--   The Definite Hyp construction uses the rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/DefiniteFiniteCount.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/DefiniteFiniteCount.lean#L23-L37

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_1e.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DefiniteFiniteCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFiniteCount
open Formalism.MainNotions.S GlobalTheory.Count

theorem GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFiniteCount.DefiniteHyp.rank_eq {B : RowsAut} {d : InfinitePlace B.I.F → ℝ} {p : ℕ}
    (h : DefiniteHyp B d p) : B.I.n = p := by sorry
