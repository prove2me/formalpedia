-- Prove2me | Theorems.hex_75.hex_90.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_toSquareBlock_mul_of_diag
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.toSquareBlock_mul_of_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:58:09.488116+00:00
-- url     : https://prove2.me/theorems/7590b15e-9287-430f-b54a-fe29bd68d98f
-- title:
--   ring Data Objects: to Square Block mul of diag
-- statement:
--   The ring Data Objects construction uses the to Square Block mul of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/Density.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/Density.lean#L48-L58

import Definitions.hex_84.hex_e8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_Statement
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.toSquareBlock_mul_of_diag {K : Type*} [CommRing K] {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (c : d → Fin m) (M N : Matrix d d K) (hM : ∀ a b, c a ≠ c b → M a b = 0) (i : Fin m) :
    (M * N).toSquareBlock c i = M.toSquareBlock c i * N.toSquareBlock c i := by sorry
