-- Prove2me | Theorems.hex_be.hex_4c.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordLevel
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordLevel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:00.376481+00:00
-- url     : https://prove2.me/theorems/be4c43bd-f553-53f5-822b-5bd37e6cbcd4
-- title:
--   Annihilator Quotient Finite: ord Level
-- statement:
--   The Annihilator Quotient Finite construction uses the ord Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L377-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/OrdBasic.lean#L377-L391

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordLevel :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] {U : Module.End R M} {V : Module.End R N} (j : M →ₗ[R] N) (hj : ∀ x, j (U x) = V (j x)), Function.Injective j → LinearMap.range V ≤ LinearMap.range j → Function.Bijective (ordMap (A' := R) j hj) := by sorry
