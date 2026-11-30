-- Prove2me | Theorems.hex_7b.hex_c7.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_PolyBij_poly_bijective
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.PolyBij.poly_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:49:11.594936+00:00
-- url     : https://prove2.me/theorems/7bc7b18c-7df0-556f-a5e9-429dafd7ca20
-- title:
--   Poly Bij: poly bijective
-- statement:
--   The Poly Bij construction uses the poly bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolyEqPolyEquiv.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolyEqPolyEquiv.lean#L60-L63

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyEqPolyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.PolyBij
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.PolyBij.poly_bijective {K : Type} [Field K] {n d : ℕ} :
    Function.Bijective (poly n K (∅ : Finset (Fin d))) := by sorry
