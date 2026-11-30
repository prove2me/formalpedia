-- Prove2me | Theorems.hex_6f.hex_98.Thm_GlobalTheory_CompanionTheory_LatticeCoset_integral_of_latticeOf_subset
-- name    : GlobalTheory.CompanionTheory.LatticeCoset.integral_of_latticeOf_subset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:18:12.057742+00:00
-- url     : https://prove2.me/theorems/6f98df98-9f43-4709-94fe-a23044d383c0
-- title:
--   Lattice Coset: integral of lattice Of subset
-- statement:
--   The Lattice Coset construction uses the integral of lattice Of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFirstProperty.lean#L49-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeFirstProperty.lean#L49-L65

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

theorem GlobalTheory.CompanionTheory.LatticeCoset.integral_of_latticeOf_subset (g g' : GL (Fin n) F)
    (h : latticeOf g' ⊆ latticeOf g) (i j : Fin n) :
    ((g⁻¹ * g' : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ intO F := by sorry
