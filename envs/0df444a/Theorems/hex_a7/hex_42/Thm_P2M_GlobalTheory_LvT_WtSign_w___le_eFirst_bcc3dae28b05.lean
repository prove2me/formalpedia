-- Prove2me | Theorems.hex_a7.hex_42.Thm_P2M_GlobalTheory_LvT_WtSign_w___le_eFirst_bcc3dae28b05
-- name    : P2M_GlobalTheory_LvT_WtSign_w___le_eFirst_bcc3dae28b05
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:48:48.228215+00:00
-- url     : https://prove2.me/theorems/a742e6ee-b58e-55a6-b4a5-41c2a94399a7
-- title:
--   P2 M Global Theory Lv T Wt Sign w   le e First bcc3dae28b05: P2 M Global Theory Lv T Wt Sign w   le e First bcc3dae28b05
-- statement:
--   The P2 M Global Theory Lv T Wt Sign w   le e First bcc3dae28b05 construction uses the P2 M Global Theory Lv T Wt Sign w   le e First bcc3dae28b05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EFirstGeOfULastNonpos.lean#L161-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EFirstGeOfULastNonpos.lean#L161-L169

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
variable {D : D7} {u : D.what₂.Word}

theorem P2M_GlobalTheory_LvT_WtSign_w___le_eFirst_bcc3dae28b05 (L : SizeData₂ D) (τ : D.what₂.Tau) (hτ : τ ∉ tops D) :
    L.sc.w'' D.R.n ≤ ((eFirst (D.hc τ) : ℚ) : ℝ) := by sorry

alias «GlobalTheory».«LvT».«WtSign».«w''_le_eFirst» := P2M_GlobalTheory_LvT_WtSign_w___le_eFirst_bcc3dae28b05
