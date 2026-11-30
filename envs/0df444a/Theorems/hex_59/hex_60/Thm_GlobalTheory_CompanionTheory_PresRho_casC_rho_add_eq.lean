-- Prove2me | Theorems.hex_59.hex_60.Thm_GlobalTheory_CompanionTheory_PresRho_casC_rho_add_eq
-- name    : GlobalTheory.CompanionTheory.PresRho.casC_rho_add_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:32:35.245995+00:00
-- url     : https://prove2.me/theorems/5960fde0-5065-4bb7-8d69-583879dbfbef
-- title:
--   Pres Rho: cas C rho add eq
-- statement:
--   The Pres Rho construction uses the cas C rho add eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirEqOfSingularWeightVector.lean#L79-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CasimirEqOfSingularWeightVector.lean#L79-L102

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

theorem GlobalTheory.CompanionTheory.PresRho.casC_rho_add_eq (μ : Fin n → ℤ) (x : U n) (hw : IsAdW μ x)
    (hu : ∀ a : Fin n × Fin n, IsUpper a → e a * x ∈ Jp n) (hx : x ∉ Jp n) :
    casC (fun k => rhoVec n k + (μ k : ℂ)) = casC (rhoVec n) := by sorry
