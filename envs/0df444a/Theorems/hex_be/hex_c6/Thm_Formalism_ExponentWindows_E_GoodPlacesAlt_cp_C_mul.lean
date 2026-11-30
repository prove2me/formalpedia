-- Prove2me | Theorems.hex_be.hex_c6.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_C_mul
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.cp_C_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:32:16.862943+00:00
-- url     : https://prove2.me/theorems/bec63f48-9d69-47c8-b6bf-62ac5e8d1a2f
-- title:
--   Good Places Alt: cp C mul
-- statement:
--   The Good Places Alt construction uses the cp C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L1237-L1247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L1237-L1247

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
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.cp_C_mul {l : O} {m : ℕ} {s : PowerSeries O} (hs : s ∈ cpI l m) :
    C l * s ∈ cpI l (m + 1) := by sorry
