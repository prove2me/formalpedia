-- Prove2me | Theorems.hex_84.hex_51.Thm_GlobalTheory_LoopC_RowGlue_mem_sup_X
-- name    : GlobalTheory.LoopC.RowGlue.mem_sup_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:07:50.187375+00:00
-- url     : https://prove2.me/theorems/845108e1-530f-5a64-90f7-cb65071c11ff
-- title:
--   Row Glue: mem sup X
-- statement:
--   The Row Glue construction uses the mem sup X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean#L320-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitRowLatticeMiddleIffGluedLattice.lean#L320-L340

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}

theorem GlobalTheory.LoopC.RowGlue.mem_sup_X (he : F0.e = D.sp.hypE) (hL : ∀ w ∈ L, w ∈ Wb D) (v : (hS D).V) :
    v ∈ L ⊔ toO (hS D) F0.X ↔
      (∀ a, (hS D).hT (D.sp.hypE a) v = 0) ∧ mid (hS D).hT D.sp.hypE D.sp.hypF v ∈ L := by sorry
