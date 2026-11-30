-- Prove2me | Theorems.hex_64.hex_76.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_mapVB_mulVB
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.rk_mapVB_mulVB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:13:40.796596+00:00
-- url     : https://prove2.me/theorems/64766d9e-3735-46bf-933b-b675de6fe5d0
-- title:
--   Local Length Bound: rk map VB mul VB
-- statement:
--   The Local Length Bound construction uses the rk map VB mul VB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkMulVBFilCris.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkMulVBFilCris.lean#L82-L89

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_fe.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVOfNotJump
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.rk_mapVB_mulVB {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    (f : V →ₗ[LL] V') (c : K₀) (x : V ⊗[Qp] B) :
    Formalism.MainNotions.RamifiedCoefficientChains.mapVB LL f (mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c x) =
      mulVB (K₀ := K₀) (B := B) (V := V') (LL := LL) c (Formalism.MainNotions.RamifiedCoefficientChains.mapVB LL f x) := by sorry
