-- Prove2me | Theorems.hex_50.hex_9e.Thm_DiscreteGroups_sglob_DzRed_val_conjT
-- name    : DiscreteGroups.sglob.DzRed.val_conjT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:38:25.654047+00:00
-- url     : https://prove2.me/theorems/509e29b8-6012-5f75-9e88-1a02b134f774
-- title:
--   Dz Red: val conj T
-- statement:
--   The Dz Red construction uses the val conj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedTil.lean#L38-L42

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

theorem DiscreteGroups.sglob.DzRed.val_conjT {n : ℕ} (a : GL (Fin n) R) (i j : Fin n) :
    ((longElt n R * GlobalTheory.CuspRep.invT n R a * (longElt n R)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      ((a⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) j.rev i.rev := by sorry
