-- Prove2me | Theorems.hex_c9.hex_67.Thm_GroundTheory_LocalField_symm_vle_iff
-- name    : GroundTheory.LocalField.symm_vle_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:20:22.460143+00:00
-- url     : https://prove2.me/theorems/c9679351-fb0e-5fef-95ce-ae21b793fdec
-- title:
--   Local Field: symm vle iff
-- statement:
--   The Local Field construction uses the symm vle iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L173-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L173-L174

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  (e : K ≃+* K') (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y)
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K']
include he

theorem GroundTheory.LocalField.symm_vle_iff (x y : K') : e.symm x ≤ᵥ e.symm y ↔ x ≤ᵥ y := by sorry
