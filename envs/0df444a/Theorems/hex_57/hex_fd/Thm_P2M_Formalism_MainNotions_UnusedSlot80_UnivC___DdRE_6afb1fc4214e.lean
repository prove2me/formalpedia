-- Prove2me | Theorems.hex_57.hex_fd.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC___DdRE_6afb1fc4214e
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UnivC___DdRE_6afb1fc4214e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:33:02.300201+00:00
-- url     : https://prove2.me/theorems/57fdf0a9-27bb-5aeb-9f3e-f778afcd383d
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Univ C   Dd RE 6afb1fc4214e: P2 M Formalism Main Notions Unused Slot80 Univ C   Dd RE 6afb1fc4214e
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Univ C   Dd RE 6afb1fc4214e construction uses the P2 M Formalism Main Notions Unused Slot80 Univ C   Dd RE 6afb1fc4214e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L69-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L69-L83

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable (ρ : Representation LL G V)

theorem P2M_Formalism_MainNotions_UnusedSlot80_UnivC___DdRE_6afb1fc4214e (τ₀ : K₀ →ₐ[Qp] LL) (τ : K →ₐ[Qp] LL)
    (hover : ∀ x : K₀, τ (algebraMap K₀ K x) = τ₀ x)
    (hsurj : Function.Surjective (algebraMap K₀ K)) {y : V ⊗[Qp] B} (hy : y ∈ DcrisL PD ρ τ₀) :
    ιV PD (LL := LL) (V := V) y ∈ DdRE PD ρ τ := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UnivC».«ι_DdRE» := P2M_Formalism_MainNotions_UnusedSlot80_UnivC___DdRE_6afb1fc4214e
