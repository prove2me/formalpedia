-- Prove2me | Theorems.hex_ab.hex_f1.Thm_GlobalTheory_Poinc_FibClosed_spMap_fractionRing_closedPoint
-- name    : GlobalTheory.Poinc.FibClosed.spMap_fractionRing_closedPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:05:59.911191+00:00
-- url     : https://prove2.me/theorems/abf1f1b0-cba1-5930-a9f9-b1f6194d28ab
-- title:
--   Fib Closed: sp Map fraction Ring closed Point
-- statement:
--   The Fib Closed construction uses the sp Map fraction Ring closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusPartGenericFibreClosedFibreDvr.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusPartGenericFibreClosedFibreDvr.lean#L69-L75

import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_0c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEmbeddingClosedAllFibres
import Definitions.hex_3b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSpecialOfLocal
import Definitions.hex_43.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusPartGenericFibreClosedFibreDvr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Poinc.FibLat GlobalTheory.Poinc.Eq8
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.FibClosed
open GlobalTheory.SplitTorus (torusMap bcMap bcIso)

theorem GlobalTheory.Poinc.FibClosed.spMap_fractionRing_closedPoint (V : Type) [CommRing V] [IsDomain V] :
    (spMap (algebraMap V (FractionRing V))) (closedPoint (FractionRing V)) = genericPoint (Sp V) := by sorry
