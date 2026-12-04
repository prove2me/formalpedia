-- Prove2me | Theorems.hex_bf.hex_29.Thm_GlobalTheory_FinSchemeRank_length_self_eq_of_ringEquiv
-- name    : GlobalTheory.FinSchemeRank.length_self_eq_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:38:20.872182+00:00
-- url     : https://prove2.me/theorems/bf291746-1852-5d3d-a9d2-d37a807824b2
-- title:
--   Fin Scheme Rank: length self eq of ring Equiv
-- statement:
--   The Fin Scheme Rank construction uses the length self eq of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiberEqCardSectionsMulLength.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiberEqCardSectionsMulLength.lean#L15-L21

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_b7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoSpecHomSpecMapAppTop
import Definitions.hex_a0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFiberEqCardSectionsMulLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinSchemeRank

theorem GlobalTheory.FinSchemeRank.length_self_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by sorry
