-- Prove2me | Theorems.hex_4c.hex_69.Thm_P2M_Formalism_BasicNotions_RowWeightLemmas_nuRow_anti__bb44c271fa92
-- name    : P2M_Formalism_BasicNotions_RowWeightLemmas_nuRow_anti__bb44c271fa92
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:23:32.74525+00:00
-- url     : https://prove2.me/theorems/4c69ec33-c859-4b50-8bd3-e1df9d485346
-- title:
--   P2 M Formalism Basic Notions Row Weight Lemmas nu Row anti  bb44c271fa92: P2 M Formalism Basic Notions Row Weight Lemmas nu Row anti  bb44c271fa92
-- statement:
--   The P2 M Formalism Basic Notions Row Weight Lemmas nu Row anti  bb44c271fa92 construction uses the P2 M Formalism Basic Notions Row Weight Lemmas nu Row anti  bb44c271fa92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L174-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L174-L178

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.RowWeightLemmas

theorem P2M_Formalism_BasicNotions_RowWeightLemmas_nuRow_anti__bb44c271fa92 (D : D7) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) (r r' : ℕ) (h : r' ≤ r)
    (hr : r < D.R.N i) : DV.nuRow D u (i + 1) τ r ≤ DV.nuRow D u (i + 1) τ r' := by sorry

alias «Formalism».«BasicNotions».«RowWeightLemmas».«nuRow_anti'» := P2M_Formalism_BasicNotions_RowWeightLemmas_nuRow_anti__bb44c271fa92
