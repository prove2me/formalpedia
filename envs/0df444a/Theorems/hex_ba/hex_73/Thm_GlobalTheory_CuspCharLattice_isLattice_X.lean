-- Prove2me | Theorems.hex_ba.hex_73.Thm_GlobalTheory_CuspCharLattice_isLattice_X
-- name    : GlobalTheory.CuspCharLattice.isLattice_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:20:59.116726+00:00
-- url     : https://prove2.me/theorems/ba738e70-593a-5774-bb98-f982e08b1ade
-- title:
--   Cusp Char Lattice: is Lattice X
-- statement:
--   The Cusp Char Lattice construction uses the is Lattice X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsLatticeDualZIdealMul.lean#L137-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsLatticeDualZIdealMul.lean#L137-L149

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
import Definitions.hex_62.hex_89.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLatticeDualZIdealMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open GlobalTheory GlobalTheory.CuspCharLattice
variable {R : Ranks} {H : Host R} {n : ℕ}

theorem GlobalTheory.CuspCharLattice.isLattice_X : ∀ (D : Formalism.BasicNotions.D7) (j : GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.Lift D.R) (c : GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.CuspGeom D j),
    Submodule.IsLattice D.host.E c.X := by sorry
