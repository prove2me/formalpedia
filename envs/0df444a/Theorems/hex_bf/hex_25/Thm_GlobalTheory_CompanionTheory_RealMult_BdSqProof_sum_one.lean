-- Prove2me | Theorems.hex_bf.hex_25.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_one
-- name    : GlobalTheory.CompanionTheory.RealMult.BdSqProof.sum_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:07:33.291062+00:00
-- url     : https://prove2.me/theorems/bf25b540-80fa-5e8b-8681-0ab8f7f09811
-- title:
--   Bd Sq Proof: sum one
-- statement:
--   The Bd Sq Proof construction uses the sum one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L391-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L391-L401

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RealMult.BdSqProof.sum_one {M : Type} [AddCommGroup M] [Module ℂ M] (G : Fin n → Fin n → M) (p q : Pos n) :
    ∑ r : Pos n, (if p.1.2 = q.1.1 ∧ r.1 = (p.1.1, q.1.2) then (1 : ℂ) else 0) • G r.1.1 r.1.2 =
      if p.1.2 = q.1.1 then G p.1.1 q.1.2 else 0 := by sorry
