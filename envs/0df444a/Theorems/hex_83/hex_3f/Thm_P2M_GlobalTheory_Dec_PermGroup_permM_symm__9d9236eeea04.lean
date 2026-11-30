-- Prove2me | Theorems.hex_83.hex_3f.Thm_P2M_GlobalTheory_Dec_PermGroup_permM_symm__9d9236eeea04
-- name    : P2M_GlobalTheory_Dec_PermGroup_permM_symm__9d9236eeea04
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:10:17.878924+00:00
-- url     : https://prove2.me/theorems/833fa865-7a8e-5812-bead-577db89b7b7b
-- title:
--   P2 M Global Theory Dec Perm Group perm M symm  9d9236eeea04: P2 M Global Theory Dec Perm Group perm M symm  9d9236eeea04
-- statement:
--   The P2 M Global Theory Dec Perm Group perm M symm  9d9236eeea04 construction uses the P2 M Global Theory Dec Perm Group perm M symm  9d9236eeea04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupStructuresPermConjInvariant.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupStructuresPermConjInvariant.lean#L123-L127

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScalarOfMultOne
import Definitions.hex_63.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupStructuresPermConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PermGroup
variable {n : ℕ}

theorem P2M_GlobalTheory_Dec_PermGroup_permM_symm__9d9236eeea04 (s : Equiv.Perm (Fin n)) (g : Matrix (Fin n) (Fin n) ℂ) :
    permM s (permM s.symm g) = g := by sorry

alias «GlobalTheory».«Dec».«PermGroup».«permM_symm'» := P2M_GlobalTheory_Dec_PermGroup_permM_symm__9d9236eeea04
