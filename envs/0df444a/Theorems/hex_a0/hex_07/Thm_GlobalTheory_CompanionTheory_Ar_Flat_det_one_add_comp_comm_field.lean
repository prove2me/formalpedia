-- Prove2me | Theorems.hex_a0.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Flat_det_one_add_comp_comm_field
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.det_one_add_comp_comm_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:46:29.21235+00:00
-- url     : https://prove2.me/theorems/a0071e47-1ac9-43ea-9ee9-41a100fddb1e
-- title:
--   Flat: det one add comp comm field
-- statement:
--   The Flat construction uses the det one add comp comm field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DetOneAddCompCommField.lean#L6-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DetOneAddCompCommField.lean#L6-L15

import Mathlib
import Definitions.hex_d6.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetOneAddCompCommField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.det_one_add_comp_comm_field {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K V] [Module.Finite K W]
    (A : V →ₗ[K] W) (B : W →ₗ[K] V) :
    LinearMap.det (1 + A ∘ₗ B) = LinearMap.det (1 + B ∘ₗ A) := by sorry
