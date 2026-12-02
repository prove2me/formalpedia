-- Prove2me | Theorems.hex_d1.hex_b5.Thm_GlobalTheory_Pass_LocDual_exists_dualLat_isOpen
-- name    : GlobalTheory.Pass.LocDual.exists_dualLat_isOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:11:15.66464+00:00
-- url     : https://prove2.me/theorems/d1b5d07e-23ad-52e1-90d4-915a284ee26c
-- title:
--   Loc Dual: exists dual Lat is Open
-- statement:
--   The Loc Dual construction uses the exists dual Lat is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDualLatticeIsOpenPerfectPairing.lean#L12-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDualLatticeIsOpenPerfectPairing.lean#L12-L130

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_71.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDualLatticeIsOpenPerfectPairing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition GlobalTheory.Pass.LocDual
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDual
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.Pass.LocDual.exists_dualLat_isOpen : ∀ {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL], GoodO (Qp := Qp) LL O →
    (∀ g, ∃ u : Oˣ, ((cycLL PD LL g : LLˣ) : LL) = algebraMap O LL (u : O)) →
    ∀ (U U' : GRep G Qp LL O) (P : U.V →ₗ[LL] U'.V →ₗ[LL] LL), IsDual1 PD U.ρ U'.ρ P →
    ∀ LT : Lattice (O := O) U.ρ, ∃ LT' : Lattice (O := O) U'.ρ, IsDualLat1 PD LT LT' P ∧ IsOpen (LT'.T : Set U'.V) := by sorry
