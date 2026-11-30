-- Prove2me | Theorems.hex_57.hex_c4.Thm_GlobalTheory_CompanionTheory_LatticeCoset_latticeOf_subset_of_integral
-- name    : GlobalTheory.CompanionTheory.LatticeCoset.latticeOf_subset_of_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:19:14.010492+00:00
-- url     : https://prove2.me/theorems/57c43e65-f2a1-41fc-a959-469ff61571e9
-- title:
--   Lattice Coset: lattice Of subset of integral
-- statement:
--   The Lattice Coset construction uses the lattice Of subset of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFirstProperty.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFirstProperty.lean#L40-L47

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_d1.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFirstProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeCoset
variable {F : Type} [Field F] [ValuativeRel F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.LatticeCoset.latticeOf_subset_of_integral (g g' : GL (Fin n) F)
    (h : ∀ i j, ((g⁻¹ * g' : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ intO F) :
    latticeOf g' ⊆ latticeOf g := by sorry
