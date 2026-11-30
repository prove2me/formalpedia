-- Prove2me | Theorems.hex_53.hex_9e.Thm_GlobalTheory_T_monomial_form_in_relative_image
-- name    : GlobalTheory.T.monomial_form_in_relative_image
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:31:52.322684+00:00
-- url     : https://prove2.me/theorems/539e15d7-750a-515d-9740-adf6e8315897
-- title:
--   T: monomial form in relative image
-- statement:
--   The T construction uses the monomial form in relative image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImageStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormInRelativeImageStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_60.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.monomial_form_in_relative_image : ∀ {K : Type} [Field K] {n d : ℕ} (S : Finset (Fin d)) (a : ℕ) (g : Gam n d) (D : {D : Finset (E n d) // D.card = a}), good g D.1 → Tset g D.1 ⊆ S → ∃ ω ∈ relOm K (I0 n K S) a, omMap (incl le_top) a ω = monW K g D := by sorry
