-- Prove2me | Theorems.hex_82.hex_1c.Thm_GlobalTheory_TwFam_Witness_formEq_delta
-- name    : GlobalTheory.TwFam.Witness.formEq_delta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:06:23.754133+00:00
-- url     : https://prove2.me/theorems/821c0665-b2f1-532e-a10a-59a1de999a8a
-- title:
--   Witness: form Eq delta
-- statement:
--   The Witness construction uses the form Eq delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsToricRankOneBis.lean#L262-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsToricRankOneBis.lean#L262-L282

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwFam
variable {R : Type} [CommRing R] [IsDomain R]
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
open GlobalTheory.TwFam.Witness

theorem GlobalTheory.TwFam.Witness.formEq_delta {D : DegPre R} (a : D.P.A ⟶ D.P.A) (k : ℕ) (mu β : D.X) :
    FormEq (dφ D a mu β (β + k • mu)) (dε k 0) (DegPre.deltaφ D (FractionRing R) k β mu) (DegPre.deltaε k) := by sorry
