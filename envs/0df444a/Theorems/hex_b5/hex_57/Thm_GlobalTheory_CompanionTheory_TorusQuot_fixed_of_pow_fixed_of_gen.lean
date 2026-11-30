-- Prove2me | Theorems.hex_b5.hex_57.Thm_GlobalTheory_CompanionTheory_TorusQuot_fixed_of_pow_fixed_of_gen
-- name    : GlobalTheory.CompanionTheory.TorusQuot.fixed_of_pow_fixed_of_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:38:52.4896+00:00
-- url     : https://prove2.me/theorems/b55731aa-d461-5a54-b5a2-426bfe70e069
-- title:
--   Torus Quot: fixed of pow fixed of gen
-- statement:
--   The Torus Quot construction uses the fixed of pow fixed of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralizedEigenvectorExists.lean#L75-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralizedEigenvectorExists.lean#L75-L101

import Mathlib
import Definitions.hex_08.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_GenericPrincipalSeries_GenericPrincipalSeries
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_60.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralizedEigenvectorExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusQuot
open Module Polynomial

theorem GlobalTheory.CompanionTheory.TorusQuot.fixed_of_pow_fixed_of_gen {V : Type} [AddCommGroup V] [Module ℂ V] (T : End ℂ V) (w : V)
    (K r : ℕ) (hK : 0 < K) (h1 : (T ^ K) w = w) (h2 : ((T - 1) ^ r) w = 0) : T w = w := by sorry
