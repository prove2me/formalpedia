-- Prove2me | Theorems.hex_ae.hex_f9.Thm_GlobalTheory_FrameColSmul_mulVec_eq_sum_col
-- name    : GlobalTheory.FrameColSmul.mulVec_eq_sum_col
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:40:51.109609+00:00
-- url     : https://prove2.me/theorems/aef9a0bc-2b77-51b0-ae5a-268e3116bfee
-- title:
--   Frame Col Smul: mul Vec eq sum col
-- statement:
--   The Frame Col Smul construction uses the mul Vec eq sum col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMulVecCompletedIdealMemCompletedIdealLattic.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMulVecCompletedIdealMemCompletedIdealLattic.lean#L30-L33

import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrConjApply
import Definitions.hex_62.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMulVecCompletedIdealMemCompletedIdealLattic
import Theorems.hex_93.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_mulVec_eq_sum_col

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
open GlobalTheory.FrameTransport
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.FrameColSmul

theorem GlobalTheory.FrameColSmul.mulVec_eq_sum_col {A : Type} [CommRing A] {n : ℕ} (P : Matrix (Fin n) (Fin n) A) (w : Fin n → A) :
    P *ᵥ w = ∑ j, (fun i => P i j * w j) := by sorry
