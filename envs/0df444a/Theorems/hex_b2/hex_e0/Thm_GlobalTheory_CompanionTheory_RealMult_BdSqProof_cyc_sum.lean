-- Prove2me | Theorems.hex_b2.hex_e0.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cyc_sum
-- name    : GlobalTheory.CompanionTheory.RealMult.BdSqProof.cyc_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:07:37.990294+00:00
-- url     : https://prove2.me/theorems/b2e0eb3f-8e25-5236-b384-a0742bbd2197
-- title:
--   Bd Sq Proof: cyc sum
-- statement:
--   The Bd Sq Proof construction uses the cyc sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L76-L79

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

theorem GlobalTheory.CompanionTheory.RealMult.BdSqProof.cyc_sum {M : Type} [AddCommGroup M] (g : ι → ι → ι → M) :
    ∑ p, ∑ q, ∑ r, g q r p = ∑ p, ∑ q, ∑ r, g p q r := by sorry
