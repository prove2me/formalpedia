-- Prove2me | Theorems.hex_cc.hex_c9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivC__V_mul_010b74bbff77
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UnivC__V_mul_010b74bbff77
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:30:41.703161+00:00
-- url     : https://prove2.me/theorems/ccc9b356-8f61-5912-a612-8c98862f9321
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Univ C  V mul 010b74bbff77: P2 M Formalism Main Notions Unused Slot80 Univ C  V mul 010b74bbff77
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Univ C  V mul 010b74bbff77 construction uses the P2 M Formalism Main Notions Unused Slot80 Univ C  V mul 010b74bbff77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L59-L67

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_UnivC__V_mul_010b74bbff77 (c : K₀) (y : V ⊗[Qp] B) :
    ιV PD (LL := LL) (V := V) (mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c y) =
      mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) (algebraMap K₀ K c)
        (ιV PD (LL := LL) (V := V) y) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UnivC».«ιV_mul» := P2M_Formalism_MainNotions_UnusedSlot80_UnivC__V_mul_010b74bbff77
