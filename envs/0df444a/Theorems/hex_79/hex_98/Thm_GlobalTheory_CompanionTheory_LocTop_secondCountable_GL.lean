-- Prove2me | Theorems.hex_79.hex_98.Thm_GlobalTheory_CompanionTheory_LocTop_secondCountable_GL
-- name    : GlobalTheory.CompanionTheory.LocTop.secondCountable_GL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:30.784421+00:00
-- url     : https://prove2.me/theorems/7998eaa7-b3a1-4534-9317-6d2dc3e83095
-- title:
--   Loc Top: second Countable GL
-- statement:
--   The Loc Top construction uses the second Countable GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapTorusSurjective.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapTorusSurjective.lean#L110-L116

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
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (n : ℕ)
variable [T2Space F]

theorem GlobalTheory.CompanionTheory.LocTop.secondCountable_GL : SecondCountableTopology (GL (Fin n) F) := by sorry
