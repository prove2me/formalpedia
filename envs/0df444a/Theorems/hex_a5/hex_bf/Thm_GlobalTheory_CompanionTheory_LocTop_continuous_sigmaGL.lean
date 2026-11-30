-- Prove2me | Theorems.hex_a5.hex_bf.Thm_GlobalTheory_CompanionTheory_LocTop_continuous_sigmaGL
-- name    : GlobalTheory.CompanionTheory.LocTop.continuous_sigmaGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:59.847378+00:00
-- url     : https://prove2.me/theorems/a5bfa186-2a45-46e4-8492-fca1a9a8b26c
-- title:
--   Loc Top: continuous sigma GL
-- statement:
--   The Loc Top construction uses the continuous sigma GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapTorusSurjective.lean#L125-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapTorusSurjective.lean#L125-L139

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_db.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapTorusSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Loc GroundTheory.LocalField Topology
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocTop
variable {k E : Type} [Field k] [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [Algebra k E]

theorem GlobalTheory.CompanionTheory.LocTop.continuous_sigmaGL (σ : E ≃ₐ[k] E) (hσ : Continuous σ) (n : ℕ) :
    Continuous (sigmaGL σ : Monoid.End (GL (Fin n) E)) := by sorry
