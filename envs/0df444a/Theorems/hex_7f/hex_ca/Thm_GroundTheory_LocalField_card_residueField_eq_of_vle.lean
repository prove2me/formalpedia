-- Prove2me | Theorems.hex_7f.hex_ca.Thm_GroundTheory_LocalField_card_residueField_eq_of_vle
-- name    : GroundTheory.LocalField.card_residueField_eq_of_vle
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:50.786249+00:00
-- url     : https://prove2.me/theorems/7fcaf58e-e27b-5a18-a1f3-64602922ff69
-- title:
--   Local Field: card residue Field eq of vle
-- statement:
--   The Local Field construction uses the card residue Field eq of vle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L202-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L202-L203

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

theorem GroundTheory.LocalField.card_residueField_eq_of_vle : Nat.card 𝓀[K'] = Nat.card 𝓀[K] := by sorry
