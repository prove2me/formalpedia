-- Prove2me | Theorems.hex_d1.hex_fd.Thm_GlobalTheory_Mum_PreUnifEven_nonempty_towerR_of_even
-- name    : GlobalTheory.Mum.PreUnifEven.nonempty_towerR_of_even
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:17:02.415526+00:00
-- url     : https://prove2.me/theorems/d1fd9fe4-0e2c-56ac-8ed5-752b30541fb8
-- title:
--   Pre Unif Even: nonempty tower R of even
-- statement:
--   The Pre Unif Even construction uses the nonempty tower R of even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreUniformisationEvenTorusCompleteNormal.lean#L27-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreUniformisationEvenTorusCompleteNormal.lean#L27-L54

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_3f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreUOfFibres
import Definitions.hex_f9.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericSquare
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_24.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationCompleteDVR
import Definitions.hex_fc.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreUniformisationEvenTorusCompleteNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.PreUnifEven
open GlobalTheory.UU GlobalTheory.LN
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mum.PreUnifEven.nonempty_towerR_of_even {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (P : CP G) (hs : IsSemiAbelian G)
    {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (Q₀ : TQ (thickObj R (maximalIdeal R) 0 G) X) (P₀ : CP (thickObj R (maximalIdeal R) 0 G))
    (lev₀ : IsLevelCP (maximalIdeal R) 0 P₀ P) (even₀ : ∃ σ : CubTriv P₀.c Q₀.i, σ.Even) :
    Nonempty (TowerR (maximalIdeal R) P X) := by sorry
