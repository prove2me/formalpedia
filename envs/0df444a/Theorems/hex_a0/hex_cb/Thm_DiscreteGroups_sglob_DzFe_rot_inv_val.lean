-- Prove2me | Theorems.hex_a0.hex_cb.Thm_DiscreteGroups_sglob_DzFe_rot_inv_val
-- name    : DiscreteGroups.sglob.DzFe.rot_inv_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:30:08.1768+00:00
-- url     : https://prove2.me/theorems/a0cb00c5-cd99-56ee-86c7-951706c363a7
-- title:
--   Dz Fe: rot inv val
-- statement:
--   The Dz Fe construction uses the rot inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCyc.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeCyc.lean#L88-L92

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_f9.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCyc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ}

theorem DiscreteGroups.sglob.DzFe.rot_inv_val {m k : ℕ} (hk : k ≤ m) (i : Fin (m + 1)) :
    (i : ℕ) = (((finRotate (m + 1) ^ k)⁻¹ i : Fin (m + 1)) : ℕ) + k ∨
      (i : ℕ) + (m + 1) = (((finRotate (m + 1) ^ k)⁻¹ i : Fin (m + 1)) : ℕ) + k := by sorry
