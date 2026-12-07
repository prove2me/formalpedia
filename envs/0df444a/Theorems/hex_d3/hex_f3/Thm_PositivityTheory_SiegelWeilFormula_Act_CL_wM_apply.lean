-- Prove2me | Theorems.hex_d3.hex_f3.Thm_PositivityTheory_SiegelWeilFormula_Act_CL_wM_apply
-- name    : PositivityTheory.SiegelWeilFormula.Act.CL.wM_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:02:17.242019+00:00
-- url     : https://prove2.me/theorems/d3f31c71-29cc-593f-b8a5-fe60b89db0bc
-- title:
--   CL: w M apply
-- statement:
--   The CL construction uses the w M apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/DMEqDiag.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/DMEqDiag.lean#L23-L29

import Definitions.hex_a6.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FrameDil
import Definitions.hex_a5.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_DMEqDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.CL
variable {R : Type} [CommRing R] {n : ℕ} (i₀ : Fin n)

theorem PositivityTheory.SiegelWeilFormula.Act.CL.wM_apply (a b : R) (u v : Fin n ⊕ Fin n) :
    wM i₀ a b u v = if u = Sum.inl i₀ then (if v = Sum.inr i₀ then a else 0) else if u = Sum.inr i₀ then
      (if v = Sum.inl i₀ then b else 0) else if u = v then 1 else 0 := by sorry
