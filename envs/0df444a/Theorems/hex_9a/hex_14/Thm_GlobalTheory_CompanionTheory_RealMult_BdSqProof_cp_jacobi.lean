-- Prove2me | Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
-- name    : GlobalTheory.CompanionTheory.RealMult.BdSqProof.cp_jacobi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:07:09.6284+00:00
-- url     : https://prove2.me/theorems/9a14bded-6945-5869-b73b-f4576c9683b8
-- title:
--   Bd Sq Proof: cp jacobi
-- statement:
--   The Bd Sq Proof construction uses the cp jacobi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L219-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L219-L231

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
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealMult.BdSqProof.cp_jacobi (p q r k : Pos n) :
    ∑ m, cp p q m * cp m r k + ∑ m, cp q r m * cp m p k + ∑ m, cp r p m * cp m q k = 0 := by sorry
