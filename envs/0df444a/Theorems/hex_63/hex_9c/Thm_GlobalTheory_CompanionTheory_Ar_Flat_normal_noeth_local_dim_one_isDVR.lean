-- Prove2me | Theorems.hex_63.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_normal_noeth_local_dim_one_isDVR
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.normal_noeth_local_dim_one_isDVR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:05:18.463+00:00
-- url     : https://prove2.me/theorems/639cedba-6717-4f5c-b0af-77ff6fcc14ce
-- title:
--   Flat: normal noeth local dim one is DVR
-- statement:
--   The Flat construction uses the normal noeth local dim one is DVR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormalNoethLocalDimOneIsDVR.lean#L5-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormalNoethLocalDimOneIsDVR.lean#L5-L14

import Mathlib
import Definitions.hex_be.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormalNoethLocalDimOneIsDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.normal_noeth_local_dim_one_isDVR : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R], ringKrullDim R = 1 → IsDiscreteValuationRing R := by sorry
