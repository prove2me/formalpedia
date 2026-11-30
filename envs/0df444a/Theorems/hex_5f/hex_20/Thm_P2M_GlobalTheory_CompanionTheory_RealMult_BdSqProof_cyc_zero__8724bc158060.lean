-- Prove2me | Theorems.hex_5f.hex_20.Thm_P2M_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cyc_zero__8724bc158060
-- name    : P2M_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cyc_zero__8724bc158060
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:06:55.219472+00:00
-- url     : https://prove2.me/theorems/5f209e95-bf8a-5c6a-aea2-100767cecc6d
-- title:
--   P2 M Global Theory Companion Theory Real Mult Bd Sq Proof cyc zero  8724bc158060: P2 M Global Theory Companion Theory Real Mult Bd Sq Proof cyc zero  8724bc158060
-- statement:
--   The P2 M Global Theory Companion Theory Real Mult Bd Sq Proof cyc zero  8724bc158060 construction uses the P2 M Global Theory Companion Theory Real Mult Bd Sq Proof cyc zero  8724bc158060 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L102-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L102-L111

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.BdSqProof
open GlobalTheory.CompanionTheory.RealMult
open CompanionTheory.D.LK (Pos key tc)
open Formalism.REAL (GlRel)
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℂ R]
  (c : ι → ι → ι → ℂ) (L an cr : ι → R)

theorem P2M_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cyc_zero__8724bc158060 {M : Type} [AddCommGroup M] [Module ℂ M] (F : ι → ι → ι → ι → ℂ) (X : ι → ι → ι → ι → M)
    (hX : ∀ k p q r, X k q r p = X k p q r) (hJ : ∀ p q r k, F p q r k + F q r p k + F r p q k = 0) :
    ∑ p, ∑ q, ∑ r, ∑ k, (-F q r p k) • X k p q r = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«RealMult».«BdSqProof».«cyc_zero'» := P2M_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cyc_zero__8724bc158060
