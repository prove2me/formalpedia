-- Prove2me | Theorems.hex_5e.hex_e0.Thm_GlobalTheory_CompanionTheory_PresRho_cas_mul_comm
-- name    : GlobalTheory.CompanionTheory.PresRho.cas_mul_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:06:52.576128+00:00
-- url     : https://prove2.me/theorems/5ee0f972-21f2-5c41-bb1a-ef6ca151ac6c
-- title:
--   Pres Rho: cas mul comm
-- statement:
--   The Pres Rho construction uses the cas mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirEqOfSingularWeightVector.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirEqOfSingularWeightVector.lean#L61-L68

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_03.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqWigMapsValueECas
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirEqOfSingularWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.cas_mul_comm (x : U n) :
    x * Formalism.REAL.Cas (fun a b : Fin n => e (a, b)) =
      Formalism.REAL.Cas (fun a b : Fin n => e (a, b)) * x := by sorry
