-- Prove2me | Theorems.hex_6b.hex_c1.Thm_Formalism_BasicNotions_Idx_hLL_spec
-- name    : Formalism.BasicNotions.Idx.hLL_spec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:27:15.27334+00:00
-- url     : https://prove2.me/theorems/6bc18f6a-78b5-54b7-bea2-eebf2780ef6b
-- title:
--   Idx: h LL spec
-- statement:
--   The Idx construction uses the h LL spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataIdx.lean#L107-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataIdx.lean#L107-L112

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Idx
open NumberField IsDedekindDomain Formalism.BasicNotions
variable (D : D7)

theorem Formalism.BasicNotions.Idx.hLL_spec (h : HermRat D) (μ : D.what₂.Tup) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (x y : D.what₂.MtL μ j) :
    D.what₂.embLL (hLL D μ j x y) = inner ℂ (D.what₂.jMt μ j x) (D.what₂.jMt μ j y) := by sorry
