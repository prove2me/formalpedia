-- Prove2me | Theorems.hex_6f.hex_1f.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_last_pos
-- name    : Formalism.BasicNotions.RowWeightLemmas.nuRow_last_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:02:13.029633+00:00
-- url     : https://prove2.me/theorems/6f1fe01c-96f2-483c-ab8d-ca1f08096676
-- title:
--   Row Weight Lemmas: nu Row last pos
-- statement:
--   The Row Weight Lemmas construction uses the nu Row last pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L145-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L145-L172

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

theorem Formalism.BasicNotions.RowWeightLemmas.nuRow_last_pos (D : D7) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) :
    0 < DV.nuRow D u (i + 1) τ (D.R.N i - 1) := by sorry
