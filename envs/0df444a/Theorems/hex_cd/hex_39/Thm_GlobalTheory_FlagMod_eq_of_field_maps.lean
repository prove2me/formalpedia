-- Prove2me | Theorems.hex_cd.hex_39.Thm_GlobalTheory_FlagMod_eq_of_field_maps
-- name    : GlobalTheory.FlagMod.eq_of_field_maps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:37:36.728801+00:00
-- url     : https://prove2.me/theorems/cd3941a6-bdd9-5473-be53-4512bd076c7b
-- title:
--   Flag Mod: eq of field maps
-- statement:
--   The Flag Mod construction uses the eq of field maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvRFrMapOfIsReduced.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvRFrMapOfIsReduced.lean#L12-L19

import Mathlib
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg

theorem GlobalTheory.FlagMod.eq_of_field_maps {S : Type} [CommRing S] [_root_.IsReduced S] {a b : S}
    (h : ∀ (L : Type) [Field L] (ψ : S →+* L), ψ a = ψ b) : a = b := by sorry
