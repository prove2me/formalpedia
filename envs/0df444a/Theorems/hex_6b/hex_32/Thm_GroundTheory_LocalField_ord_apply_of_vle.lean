-- Prove2me | Theorems.hex_6b.hex_32.Thm_GroundTheory_LocalField_ord_apply_of_vle
-- name    : GroundTheory.LocalField.ord_apply_of_vle
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:43.747204+00:00
-- url     : https://prove2.me/theorems/6b32ac88-ba9a-55e5-9726-c6258a7b4567
-- title:
--   Local Field: ord apply of vle
-- statement:
--   The Local Field construction uses the ord apply of vle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L211-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L211-L227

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
include he

theorem GroundTheory.LocalField.ord_apply_of_vle (x : Kˣ) : ord (e (x : K)) = ord (x : K) := by sorry
