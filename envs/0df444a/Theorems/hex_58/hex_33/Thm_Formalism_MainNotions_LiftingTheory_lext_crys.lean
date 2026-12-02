-- Prove2me | Theorems.hex_58.hex_33.Thm_Formalism_MainNotions_LiftingTheory_lext_crys
-- name    : Formalism.MainNotions.LiftingTheory.lext_crys
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:58.914826+00:00
-- url     : https://prove2.me/theorems/583379b6-e222-5bba-8f6d-229f4bbfadc0
-- title:
--   Lifting Theory: lext crys
-- statement:
--   The Lifting Theory construction uses the lext crys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L2480-L2599
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L2480-L2599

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
variable {V U V' : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [AddCommGroup U] [Module LL U] [Module Qp U] [IsScalarTower Qp LL U]
    [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']

theorem Formalism.MainNotions.LiftingTheory.lext_crys [FiniteDimensional Qp LL] [FiniteDimensional LL V] [FiniteDimensional LL U]
    (ρ : Representation LL G V) (ρU : Representation LL G U) (ρp : Representation LL G (V × U))
    (lam : U →ₗ[LL] LL) (c : G → V) (hU : ∀ g y, ρU g y = y)
    (hp : ∀ g z, ρp g z = (ρ g z.1 + lam z.2 • c g, z.2)) (x₀ : V ⊗[Qp] B)
    (hx₀ : ∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD ρ g x₀ - x₀) (hV : IsCrys PD ρ)
    (hUc : IsCrys PD ρU) : IsCrys PD ρp := by sorry
