-- Prove2me | Theorems.hex_63.hex_c7.Thm_GlobalTheory_RayEv_eigMap_exact
-- name    : GlobalTheory.RayEv.eigMap_exact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:20:23.468964+00:00
-- url     : https://prove2.me/theorems/63c7ff0c-785c-5551-a5ca-d827849eadb0
-- title:
--   Ray Ev: eig Map exact
-- statement:
--   The Ray Ev construction uses the eig Map exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NatToBEquivariant.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NatToBEquivariant.lean#L35-L50

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LogAbsVpOfNormalised
import Definitions.hex_56.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicColimitOfIsNilpotent
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Definitions.hex_ed.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ApolarMonomial
import Definitions.hex_5a.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NatToBEquivariant
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.EigenSplit GlobalTheory.DeRham GlobalTheory.Cris
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RayEv

theorem GlobalTheory.RayEv.eigMap_exact {R S O : Type} [CommRing R] [CommRing S] [CommRing O] (f : R →+* S) {K G B : Over (Sp R)}
    [GrpObj K] [IsCommMonObj K] [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B] {c : OAct O K} {a : OAct O G}
    {b : OAct O B} {i : K ⟶ G} {q : G ⟶ B} (hi : IsLinearHom c a i) (hq : IsLinearHom a b q)
    (h : IsPullback i (toUnit K) q η[B]) (σ : O →+* S) :
    Function.Injective (eigMap f hi σ) ∧ Function.Exact (eigMap f hi σ) (eigMap f hq σ) := by sorry
