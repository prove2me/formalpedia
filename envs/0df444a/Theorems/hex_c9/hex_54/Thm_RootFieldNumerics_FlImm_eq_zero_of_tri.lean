-- Prove2me | Theorems.hex_c9.hex_54.Thm_RootFieldNumerics_FlImm_eq_zero_of_tri
-- name    : RootFieldNumerics.FlImm.eq_zero_of_tri
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:06.044074+00:00
-- url     : https://prove2.me/theorems/c954eca1-982d-5790-80da-611cba4428ca
-- title:
--   Fl Imm: eq zero of tri
-- statement:
--   The Fl Imm construction uses the eq zero of tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean#L91-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/EqZeroOfTri.lean#L91-L105

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_62.hex_95.Def_Development_WeilBound_CoreStatements_FlagImmersions_EqZeroOfTri
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Filter Topology Matrix
open RootFieldNumerics.FlImm
variable {N e : ℕ}

theorem RootFieldNumerics.FlImm.eq_zero_of_tri {L W : Matrix (Fin N) (Fin N) ℂ} (hd : IsUnit L.det) (hL : ∀ a b, a < b → L a b = 0)
    (hW : W.BlockTriangular id) (h : ∀ a b, a ≤ b → (L * W) a b = 0) : W = 0 := by sorry
