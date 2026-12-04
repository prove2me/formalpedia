-- Prove2me | Theorems.hex_c4.hex_a1.Thm_GlobalTheory_LvT_WtSign_eFirst_ge_of_b_le
-- name    : GlobalTheory.LvT.WtSign.eFirst_ge_of_b_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:36:05.023189+00:00
-- url     : https://prove2.me/theorems/c4a16d2d-d1a7-56ec-8c1e-a1075b88e992
-- title:
--   Wt Sign: e First ge of b le
-- statement:
--   The Wt Sign construction uses the e First ge of b le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EFirstGeOfULastNonpos.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EFirstGeOfULastNonpos.lean#L67-L81

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.WtSign

theorem GlobalTheory.LvT.WtSign.eFirst_ge_of_b_le {R : Ranks} (P : HCParam R)
    (h : P.b ⟨R.m - 1, by have := m_pos R; omega⟩ ≤ 2 * P.b ⟨0, m_pos R⟩) : (R.k : ℚ) / 2 ≤ eFirst P := by sorry
