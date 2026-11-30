-- Prove2me | Theorems.hex_7f.hex_1c.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_ideal_smul_submodule_le
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.ideal_smul_submodule_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:29:01.806055+00:00
-- url     : https://prove2.me/theorems/7f1c90c5-9068-4939-b653-f7afd51e5e2f
-- title:
--   Good Places Alt: ideal smul submodule le
-- statement:
--   The Good Places Alt construction uses the ideal smul submodule le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L867-L867
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L867-L867

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.ideal_smul_submodule_le (I : Ideal R) (S : Submodule R V) : I • S ≤ S := by sorry
