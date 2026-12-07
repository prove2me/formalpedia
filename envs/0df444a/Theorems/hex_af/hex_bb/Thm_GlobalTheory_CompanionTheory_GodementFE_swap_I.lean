-- Prove2me | Theorems.hex_af.hex_bb.Thm_GlobalTheory_CompanionTheory_GodementFE_swap_I
-- name    : GlobalTheory.CompanionTheory.GodementFE.swap_I
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:17.389485+00:00
-- url     : https://prove2.me/theorems/afbb9197-4253-503e-9de5-efcc53edd518
-- title:
--   Godement FE: swap I
-- statement:
--   The Godement FE construction uses the swap I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L380-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L380-L422

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.swap_I (f : SchwartzMap (Fin 2 → ℂ) ℂ) (q r : ℤ) (s s' : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) (h0' : 0 < s'.re) (h1' : s'.re < 1) :
    ∫ x : ℂˣ, chC q s' x * ∫ u : ℂˣ, f ![-(u : ℂ), (x : ℂ)] * chC r s u ∂mulC ∂mulC =
      (-1) ^ r * ∫ x : ℂˣ, chC r s x * ∫ u : ℂˣ, f ![(x : ℂ), (u : ℂ)] * chC q s' u ∂mulC ∂mulC := by sorry
