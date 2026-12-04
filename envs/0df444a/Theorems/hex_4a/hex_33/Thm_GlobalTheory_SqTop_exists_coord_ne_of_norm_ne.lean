-- Prove2me | Theorems.hex_4a.hex_33.Thm_GlobalTheory_SqTop_exists_coord_ne_of_norm_ne
-- name    : GlobalTheory.SqTop.exists_coord_ne_of_norm_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:38:37.164755+00:00
-- url     : https://prove2.me/theorems/4a3383a0-f406-5170-91e9-b3915eaeb647
-- title:
--   Sq Top: exists coord ne of norm ne
-- statement:
--   The Sq Top construction uses the exists coord ne of norm ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareBottomHalfRankSumLeHalfRank.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareBottomHalfRankSumLeHalfRank.lean#L11-L16

import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_da.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomHalfRankSumLeHalfRank
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory GlobalTheory.SqTop

theorem GlobalTheory.SqTop.exists_coord_ne_of_norm_ne {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ}
    (P : GlobalTheory.NormSum.Pair D cc δ t0 Q) (h : P.norm ≠ 0) : ∃ g T, P.coord g T ≠ 0 := by sorry
