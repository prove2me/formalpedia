-- Prove2me | Theorems.hex_b3.hex_62.Thm_GlobalTheory_T_full_lattice_contains_scaled_basis
-- name    : GlobalTheory.T.full_lattice_contains_scaled_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:11:17.080271+00:00
-- url     : https://prove2.me/theorems/b3623de4-8054-5838-9fc6-ce431ec4d616
-- title:
--   T: full lattice contains scaled basis
-- statement:
--   The T construction uses the full lattice contains scaled basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullLatticeContainsScaledBasisStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullLatticeContainsScaledBasisStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticeContainsScaledBasis
import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_07.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticeContainsScaledBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.full_lattice_contains_scaled_basis : ∀ (K : Type) [Field K] [NumberField K] (g : ℕ) (L : Submodule (𝓞 K) (Fin g → K)), Full L → ∃ D : ℕ, 0 < D ∧ ∀ k : Fin g, (D : K) • (Pi.single k 1 : Fin g → K) ∈ L := by sorry
