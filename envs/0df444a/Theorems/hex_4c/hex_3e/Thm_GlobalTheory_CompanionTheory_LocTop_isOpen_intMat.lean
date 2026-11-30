-- Prove2me | Theorems.hex_4c.hex_3e.Thm_GlobalTheory_CompanionTheory_LocTop_isOpen_intMat
-- name    : GlobalTheory.CompanionTheory.LocTop.isOpen_intMat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:24.356166+00:00
-- url     : https://prove2.me/theorems/4c3e8a69-a007-4d37-8b62-e227f114589b
-- title:
--   Loc Top: is Open int Mat
-- statement:
--   The Loc Top construction uses the is Open int Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapTorusSurjective.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapTorusSurjective.lean#L41-L51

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

theorem GlobalTheory.CompanionTheory.LocTop.isOpen_intMat : IsOpen (intMat F n) := by sorry
