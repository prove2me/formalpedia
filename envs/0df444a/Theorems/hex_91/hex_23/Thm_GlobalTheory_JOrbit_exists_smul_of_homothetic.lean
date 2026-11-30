-- Prove2me | Theorems.hex_91.hex_23.Thm_GlobalTheory_JOrbit_exists_smul_of_homothetic
-- name    : GlobalTheory.JOrbit.exists_smul_of_homothetic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:45.720597+00:00
-- url     : https://prove2.me/theorems/91238cb2-56af-531f-9f12-4a0df54a51e2
-- title:
--   JOrbit: exists smul of homothetic
-- statement:
--   The JOrbit construction uses the exists smul of homothetic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JInvariantEqualSl2Orbit.lean#L13-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JInvariantEqualSl2Orbit.lean#L13-L82

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JInvariantEqualSl2Orbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.JOrbit
open GroundTheory.Global.Elliptic

theorem GlobalTheory.JOrbit.exists_smul_of_homothetic (τ σ : ℍ) {c : ℂ} (hc : c ≠ 0)
    (h : ((latticeOfTau τ).lattice : Set ℂ) = (c * ·) '' (latticeOfTau σ).lattice) :
    ∃ γ : SL(2, ℤ), τ = γ • σ := by sorry
