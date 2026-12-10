-- Prove2me | Theorems.hex_8f.hex_54.Thm_GlobalTheory_PolFan_isPartOfBasis_of_injective
-- name    : GlobalTheory.PolFan.isPartOfBasis_of_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:11:13.513822+00:00
-- url     : https://prove2.me/theorems/8f549aea-4906-5135-93ef-1fb69b427547
-- title:
--   Pol Fan: is Part Of Basis of injective
-- statement:
--   The Pol Fan construction uses the is Part Of Basis of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPartOfBasisOfInjective.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPartOfBasisOfInjective.lean#L8-L38

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_26.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPartOfBasisOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.isPartOfBasis_of_injective {L L' : Type} [AddCommGroup L] [AddCommGroup L'] {m : ℕ} (f : L →ₗ[ℤ] L')
    (hf : Function.Injective f) {v : Fin m → L} (h : IsPartOfBasis fun i => f (v i)) : IsPartOfBasis v := by sorry
