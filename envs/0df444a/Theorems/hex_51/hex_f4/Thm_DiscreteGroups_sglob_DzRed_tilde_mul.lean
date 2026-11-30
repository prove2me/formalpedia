-- Prove2me | Theorems.hex_51.hex_f4.Thm_DiscreteGroups_sglob_DzRed_tilde_mul
-- name    : DiscreteGroups.sglob.DzRed.tilde_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:24:46.744353+00:00
-- url     : https://prove2.me/theorems/51f46afc-de7d-50f1-bf8f-50a2fa64c723
-- title:
--   Dz Red: tilde mul
-- statement:
--   The Dz Red construction uses the tilde mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L114-L115

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {R : Type} [CommRing R]

theorem DiscreteGroups.sglob.DzRed.tilde_mul {n : ℕ} (x y : GL (Fin n) R) : tilde (x * y) = tilde x * GlobalTheory.CuspRep.invT n R y := by sorry
