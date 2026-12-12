-- Prove2me | Theorems.hex_90.hex_fe.Thm_GlobalTheory_Desc_ModPi_span_add
-- name    : GlobalTheory.Desc.ModPi.span_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:14:53.738655+00:00
-- url     : https://prove2.me/theorems/90fe4a1b-3cb4-5b8a-b57a-531b29ac572a
-- title:
--   Mod Pi: span add
-- statement:
--   The Mod Pi construction uses the span add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSpanVanishingEqUniformiserMul.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSpanVanishingEqUniformiserMul.lean#L35-L43

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_ae.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeSendsClosedFibreGenericPointDvrStatement
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularAtPointFunctionFieldMapOfGenericPointCompStatement
import Definitions.hex_2a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDvrClosedFibreStalkUniformiserStatement
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldLinearIndependentClosedFibreGenericPStatement
import Definitions.hex_55.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSpanVanishingEqUniformiserMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.ModPi

theorem GlobalTheory.Desc.ModPi.span_add {R₁ F₁ : Type} [CommRing R₁] [CommRing F₁] (c : R₁ →+* F₁) {S : Set F₁} {v w : F₁}
    (hv : v ∈ spanBy c S) (hw : w ∈ spanBy c S) : v + w ∈ spanBy c S := by sorry
