-- Prove2me | Theorems.hex_5a.hex_7c.Thm_GlobalTheory_CuspCharLattice_exists_den
-- name    : GlobalTheory.CuspCharLattice.exists_den
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:36:56.918817+00:00
-- url     : https://prove2.me/theorems/5a7cb133-857a-5173-b6d4-bec43fb79b21
-- title:
--   Cusp Char Lattice: exists den
-- statement:
--   The Cusp Char Lattice construction uses the exists den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsLatticeDualZIdealMul.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsLatticeDualZIdealMul.lean#L38-L50

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
import Definitions.hex_62.hex_89.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLatticeDualZIdealMul
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den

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
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CuspCharLattice.exists_den {n : ℕ} {M : Submodule (𝓞 K) (Fin n → K)} (hM : M.FG) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ x ∈ M, ∀ i, d • x i ∈ (1 : Submodule (𝓞 K) K) := by sorry
