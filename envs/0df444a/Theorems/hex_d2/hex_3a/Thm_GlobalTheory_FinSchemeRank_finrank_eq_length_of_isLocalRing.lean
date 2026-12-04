-- Prove2me | Theorems.hex_d2.hex_3a.Thm_GlobalTheory_FinSchemeRank_finrank_eq_length_of_isLocalRing
-- name    : GlobalTheory.FinSchemeRank.finrank_eq_length_of_isLocalRing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:38:20.886193+00:00
-- url     : https://prove2.me/theorems/d23a03b1-42ff-5e04-876d-b87e31c9d7e3
-- title:
--   Fin Scheme Rank: finrank eq length of is Local Ring
-- statement:
--   The Fin Scheme Rank construction uses the finrank eq length of is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiberEqCardSectionsMulLength.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankFiberEqCardSectionsMulLength.lean#L23-L39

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

theorem GlobalTheory.FinSchemeRank.finrank_eq_length_of_isLocalRing (k : Type*) [Field k] [IsAlgClosed k] (A : Type*) [CommRing A]
    [IsLocalRing A] [Algebra k A] [Module.Finite k A] :
    (Module.finrank k A : ℕ∞) = Module.length A A := by sorry
