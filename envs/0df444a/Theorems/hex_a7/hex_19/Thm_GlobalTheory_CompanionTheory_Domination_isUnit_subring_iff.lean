-- Prove2me | Theorems.hex_a7.hex_19.Thm_GlobalTheory_CompanionTheory_Domination_isUnit_subring_iff
-- name    : GlobalTheory.CompanionTheory.Domination.isUnit_subring_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:19.311725+00:00
-- url     : https://prove2.me/theorems/a7193a6c-ecbd-4328-aaa0-eba1b3bb5e87
-- title:
--   Domination: is Unit subring iff
-- statement:
--   The Domination construction uses the is Unit subring iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringIntegralClosureMax.lean#L5-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringIntegralClosureMax.lean#L5-L15

import Mathlib
import Definitions.hex_bf.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Domination

theorem GlobalTheory.CompanionTheory.Domination.isUnit_subring_iff {K : Type} [Field K] (D : Subring K) (d : D) :
    IsUnit d ↔ (d : K) ≠ 0 ∧ (d : K)⁻¹ ∈ D := by sorry
