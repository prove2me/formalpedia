-- Prove2me | Theorems.hex_98.hex_af.Thm_GlobalTheory_CompanionTheory_LinRedFactor_isCompact_unitary_fin
-- name    : GlobalTheory.CompanionTheory.LinRedFactor.isCompact_unitary_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:03:06.973445+00:00
-- url     : https://prove2.me/theorems/98af50ec-18b5-5bdb-8a38-32a89c7fb1d8
-- title:
--   Lin Red Factor: is Compact unitary fin
-- statement:
--   The Lin Red Factor construction uses the is Compact unitary fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanLocalToGlobal.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanLocalToGlobal.lean#L11-L24

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_97.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRedFactor
open GlobalTheory.LinRed
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LinRedFactor.isCompact_unitary_fin :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by sorry
