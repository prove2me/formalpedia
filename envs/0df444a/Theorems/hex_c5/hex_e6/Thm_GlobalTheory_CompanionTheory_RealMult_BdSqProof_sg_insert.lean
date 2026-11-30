-- Prove2me | Theorems.hex_c5.hex_e6.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sg_insert
-- name    : GlobalTheory.CompanionTheory.RealMult.BdSqProof.sg_insert
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:07:36.073278+00:00
-- url     : https://prove2.me/theorems/c5e6ed87-42c9-5f68-8189-4e883c93ce28
-- title:
--   Bd Sq Proof: sg insert
-- statement:
--   The Bd Sq Proof construction uses the sg insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L296-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L296-L302

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Theorems.hex_63.hex_7d.Thm_CompanionTheory_D_LK_Car_sg_insert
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

theorem GlobalTheory.CompanionTheory.RealMult.BdSqProof.sg_insert (i : Ix n) {j : Ix n} {A : Finset (Ix n)} (h : j ∉ A) :
    sgR i (insert j A) = tw i j * sgR i A := by sorry
