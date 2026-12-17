-- Prove2me | Theorems.hex_86.hex_bc.Thm_GlobalTheory_AlterationOrder_isFinite_spMap_int
-- name    : GlobalTheory.AlterationOrder.isFinite_spMap_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:35:57.947418+00:00
-- url     : https://prove2.me/theorems/86bc03ab-8d4e-55e3-aa7f-712d87037890
-- title:
--   Alteration Order: is Finite sp Map int
-- statement:
--   The Alteration Order construction uses the is Finite sp Map int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArithVarOfInt.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArithVarOfInt.lean#L11-L16

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_25.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcFlag
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_47.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarOfInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CovTest GlobalTheory.Published
open GlobalTheory GlobalTheory.AlterationOrder

theorem GlobalTheory.AlterationOrder.isFinite_spMap_int (k : Type) [CommRing k] (h : Module.Finite ℤ k) :
    IsFinite (spMap (Int.castRingHom k)) := by sorry
