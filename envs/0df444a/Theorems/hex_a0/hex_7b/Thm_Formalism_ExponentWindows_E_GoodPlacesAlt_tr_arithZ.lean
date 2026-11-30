-- Prove2me | Theorems.hex_a0.hex_7b.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_tr_arithZ
-- name    : Formalism.ExponentWindows.E.GoodPlacesAlt.tr_arithZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:37:34.979489+00:00
-- url     : https://prove2.me/theorems/a07b9a15-a51d-5e81-a6bb-59dd47104e9a
-- title:
--   Good Places Alt: tr arith Z
-- statement:
--   The Good Places Alt construction uses the tr arith Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L301-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean#L301-L316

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
open Formalism.ExponentWindows.E.GoodPlacesAlt

theorem Formalism.ExponentWindows.E.GoodPlacesAlt.tr_arithZ (lam D y M r a sg : ℤ) (hl : 2 ≤ lam) (hD : 1 ≤ D)
    (hs : (y * D + M) * (lam + 1) ≤ sg * (D * lam ^ 2)) (ha : lam * a ≤ (lam + 1) * r)
    (hsa : sg + 1 ≤ a) : M ≤ D * (lam * r - y - a + sg) := by sorry
