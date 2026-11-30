-- Prove2me | Theorems.hex_77.hex_c9.Thm_GlobalTheory_CuspCharLattice_isLattice_dualZ
-- name    : GlobalTheory.CuspCharLattice.isLattice_dualZ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:36:54.211139+00:00
-- url     : https://prove2.me/theorems/77c944f6-866a-5736-8f7b-23dd0e280d30
-- title:
--   Cusp Char Lattice: is Lattice dual Z
-- statement:
--   The Cusp Char Lattice construction uses the is Lattice dual Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsLatticeDualZIdealMul.lean#L56-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsLatticeDualZIdealMul.lean#L56-L95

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

theorem GlobalTheory.CuspCharLattice.isLattice_dualZ (Y : Submodule (𝓞 H.E) (V H n))
    (h1 : ∀ i, ∃ c : H.E, c ≠ 0 ∧ (Pi.single i c : V H n) ∈ Y)
    (h2 : ∃ d : 𝓞 H.E, d ≠ 0 ∧ ∀ x ∈ Y, ∀ i, d • x i ∈ (1 : Submodule (𝓞 H.E) H.E)) :
    Submodule.IsLattice H.E (dualZ Y) := by sorry
