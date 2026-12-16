-- Prove2me | Theorems.hex_7c.hex_f0.Thm_GlobalTheory_CountRow_row_counts_of_ties
-- name    : GlobalTheory.CountRow.row_counts_of_ties
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:28:22.965817+00:00
-- url     : https://prove2.me/theorems/7cf09a94-05a8-55c6-b145-663e8c422380
-- title:
--   Count Row: row counts of ties
-- statement:
--   The Count Row construction uses the row counts of ties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowCountsOfLinkedTies.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RowCountsOfLinkedTies.lean#L14-L23

import Mathlib
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_34.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountConstantsOfSiegelWeil
import Definitions.hex_02.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IrreducibilityRowOfConcreteAutomorphicDataStatement
import Definitions.hex_2a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsFinDimLink
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_f8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowCountsOfLinkedTies
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
  GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.Cp
open GlobalTheory GlobalTheory.CountRow

theorem GlobalTheory.CountRow.row_counts_of_ties : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∀ (Q : V4.Slot) (Lk : LkT Bundle),
    Row Q Lk (AtAll fun D _ _ _ => ∃ (X : HidaSetting D) (G : GoodOp X) (ι : D.s.HH ≃ₗᵢ[ℂ] HHX X),
      AutTie D X.B X.pl ∧ RowDictTie X G ι ∧ GlobalTheory.LabPin.LabTie X ι) → R1.CountsIrreducibilityConstants Q Lk := by sorry
