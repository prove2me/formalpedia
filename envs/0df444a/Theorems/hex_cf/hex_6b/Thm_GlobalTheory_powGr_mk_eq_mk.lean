-- Prove2me | Theorems.hex_cf.hex_6b.Thm_GlobalTheory_powGr_mk_eq_mk
-- name    : GlobalTheory.powGr.mk_eq_mk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:54:37.681014+00:00
-- url     : https://prove2.me/theorems/cf6b3aa8-9741-50f3-9e33-b9c60efb8075
-- title:
--   pow Gr: mk eq mk
-- statement:
--   The pow Gr construction uses the mk eq mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/IsQuasiRegularSeqSelfIffLocalizationMaximal.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/IsQuasiRegularSeqSelfIffLocalizationMaximal.lean#L142-L144

import Mathlib
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory
variable {R : Type*} [CommRing R]
open GlobalTheory.powGr
variable (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] (a : ℕ)
variable {I M a}

theorem GlobalTheory.powGr.mk_eq_mk (x y : ↥(I ^ a • ⊤ : Submodule R M)) :
    mk I M a x = mk I M a y ↔ (x : M) - y ∈ (I ^ (a + 1) • ⊤ : Submodule R M) := by sorry
