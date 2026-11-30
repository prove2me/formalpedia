-- Prove2me | Theorems.hex_61.hex_24.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_tw_mul_self
-- name    : GlobalTheory.CompanionTheory.RealMult.BdSqProof.tw_mul_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:36:13.758135+00:00
-- url     : https://prove2.me/theorems/6124df7d-56ff-4a0d-893e-87a101c26595
-- title:
--   Bd Sq Proof: tw mul self
-- statement:
--   The Bd Sq Proof construction uses the tw mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L282-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L282-L283

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Theorems.hex_4c.hex_6e.Thm_CompanionTheory_D_LK_Car_tw_mul_self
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

theorem GlobalTheory.CompanionTheory.RealMult.BdSqProof.tw_mul_self (i j : Ix n) : tw i j * tw i j = 1 := by sorry
