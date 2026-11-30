-- Prove2me | Theorems.hex_74.hex_31.Thm_GlobalTheory_CompanionTheory_LinRedFactor_isCompact_maxCpt
-- name    : GlobalTheory.CompanionTheory.LinRedFactor.isCompact_maxCpt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:03:22.202674+00:00
-- url     : https://prove2.me/theorems/74313347-3ac4-5931-9d86-0dbbc16bb8fa
-- title:
--   Lin Red Factor: is Compact max Cpt
-- statement:
--   The Lin Red Factor construction uses the is Compact max Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanLocalToGlobal.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CartanLocalToGlobal.lean#L57-L64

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

theorem GlobalTheory.CompanionTheory.LinRedFactor.isCompact_maxCpt {G : Set (Matrix (Fin n) (Fin n) ℂ)} (hG : IsLinRed G) :
    IsCompact (maxCpt G) := by sorry
