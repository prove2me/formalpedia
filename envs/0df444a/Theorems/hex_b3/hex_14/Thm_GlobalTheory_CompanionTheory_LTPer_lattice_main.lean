-- Prove2me | Theorems.hex_b3.hex_14.Thm_GlobalTheory_CompanionTheory_LTPer_lattice_main
-- name    : GlobalTheory.CompanionTheory.LTPer.lattice_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:27.670225+00:00
-- url     : https://prove2.me/theorems/b3148fa5-21f3-56cf-b6f5-2518461f05ca
-- title:
--   LTPer: lattice main
-- statement:
--   The LTPer construction uses the lattice main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFBOfNear.lean#L196-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemFBOfNear.lean#L196-L229

import Mathlib
import Definitions.hex_2e.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WBMemLatS
import Definitions.hex_4e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatSFiniteSpan
import Definitions.hex_55.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdicSumExists
import Definitions.hex_ab.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TchNeMulOfPowEq
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_b3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFBOfNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer

theorem GlobalTheory.CompanionTheory.LTPer.lattice_main : ∀ {l : ℕ} [Fact l.Prime] (K' : IntermediateField ℚ_[l] (Om l)) [FiniteDimensional ℚ_[l] K'] [Normal ℚ_[l] K'],
    ∃ S : Subring (Formalism.Per6.BdRp l), (∀ a, wB l a ∈ S) ∧
      (∀ x ∈ K', IsIntegral ℤ_[l] x → rB l x ∈ S) ∧
      (∀ (g : GQ l), ∀ s ∈ S, actB g s ∈ S) ∧ (∀ s ∈ S, ‖thB l s‖ ≤ 1) ∧
      ∀ x ∈ K', IsIntegral ℤ_[l] x → x ≠ 0 → ‖((x : Om l) : ℂ_[l])‖ < 1 →
        PerEnv S (FB l) (rB l x) ∧ ∀ u : Tl l, u ≠ 0 → ∀ s ∈ S, tch l u ≠ rB l x * s := by sorry
