-- Prove2me | Theorems.hex_99.hex_bb.Thm_Formalism_MainNotions_LiftingTheory_linj_mid
-- name    : Formalism.MainNotions.LiftingTheory.linj_mid
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:17:16.111236+00:00
-- url     : https://prove2.me/theorems/99bb29f7-fba4-5a97-8437-7df14eae2401
-- title:
--   Lifting Theory: linj mid
-- statement:
--   The Lifting Theory construction uses the linj mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L2171-L2215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L2171-L2215

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA] [Algebra O RW]
    {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}

theorem Formalism.MainNotions.LiftingTheory.linj_mid (W : LocWach PD LL O v n) (E : EtTie W RA RW inclR φR gR πA)
    {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L)
    (hses : IsSESLat (Qp := Qp) ι π) (S₀ : Set (TW RW T₀)) (S₁ : Set (TW RW T₁))
    (hS : ∀ r : ↥T₁.L.T →ₗ[O] ↥T₀.L.T, ∀ y ∈ S₁,
      TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) r y ∈ S₀)
    (hF₀ : ∀ b, b ∈ S₀ → (∀ g, W.resΓ g = 1 → TWact (gR g) T₀ g b = b) → ∃ x₀, E.jD T₀ x₀ = b)
    (hF₁ : ∀ x, E.jD T₁ x ∈ S₁) :
    ∀ x : W.DD T₁, W.map π x = 0 → ∃ x₀, W.map ι x₀ = x := by sorry
