-- Prove2me | Theorems.hex_87.hex_26.Thm_GlobalTheory_FiniteTorsLift_isAdicColimit_of_isFinite_noetherian
-- name    : GlobalTheory.FiniteTorsLift.isAdicColimit_of_isFinite_noetherian
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:02:45.759016+00:00
-- url     : https://prove2.me/theorems/87266fad-a1e9-59a0-b9af-4b61a928be2e
-- title:
--   Finite Tors Lift: is Adic Colimit of is Finite noetherian
-- statement:
--   The Finite Tors Lift construction uses the is Adic Colimit of is Finite noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAdicColimitOfIsFiniteNoetherian.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/IsAdicColimitOfIsFiniteNoetherian.lean#L18-L33

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_4a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAdicColimitOfIsFiniteNoetherian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.FiniteTorsLift
open GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.TorsionFormCompare

theorem GlobalTheory.FiniteTorsLift.isAdicColimit_of_isFinite_noetherian {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hc : IsAdicComplete (maximalIdeal R) R) (N : Over (Sp R)) [IsFinite N.hom] :
    IsAdicColimit (maximalIdeal R) N := by sorry
