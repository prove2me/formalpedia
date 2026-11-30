-- Prove2me | Theorems.hex_54.hex_3c.Thm_Formalism_L2_NC_units_zpow_map
-- name    : Formalism.L2.NC.units_zpow_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:56:08.921803+00:00
-- url     : https://prove2.me/theorems/543c7b97-a8ee-4701-9f09-a0aa8211b717
-- title:
--   NC: units zpow map
-- statement:
--   The NC construction uses the units zpow map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L211-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L211-L215

import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC

theorem Formalism.L2.NC.units_zpow_map {O : Type} [CommRing O] (f : O →+* ℂ) (u : Oˣ) (n : ℤ) :
    f ((u ^ n : Oˣ) : O) = (f (u : O)) ^ n := by sorry
