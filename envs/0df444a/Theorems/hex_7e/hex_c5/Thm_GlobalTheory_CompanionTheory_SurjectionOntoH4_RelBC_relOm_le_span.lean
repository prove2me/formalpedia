-- Prove2me | Theorems.hex_7e.hex_c5.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelBC_relOm_le_span
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.relOm_le_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:36.386369+00:00
-- url     : https://prove2.me/theorems/7ec515f7-f8f5-57ef-9705-558138c65cfb
-- title:
--   Rel BC: rel Om le span
-- statement:
--   The Rel BC construction uses the rel Om le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartFormsBaseChange.lean#L174-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartFormsBaseChange.lean#L174-L260

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ac.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChange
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
open GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
open TensorProduct

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.relOm_le_span {K R₀ R : Type} [CommRing K] [CommRing R₀] [CommRing R] [Algebra K R₀] [Algebra K R]
    (θ : R₀ →ₐ[K] R)
    (hD : ∀ ω : Ω[R⁄K], ω ∈ Submodule.span R (Set.range fun h => KaehlerDifferential.D K R (θ h)))
    (I₀ : Ideal R₀) (J : Ideal R) (hJ : J ≤ Ideal.span (θ '' (I₀ : Set R₀))) (a : ℕ) :
    relOm K J a ≤ Submodule.span R (Set.range fun x : relOm K I₀ a => omMap θ a (x : Om K R₀ a)) := by sorry
