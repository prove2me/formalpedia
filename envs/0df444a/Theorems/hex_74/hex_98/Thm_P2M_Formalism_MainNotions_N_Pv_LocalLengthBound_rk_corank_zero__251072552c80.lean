-- Prove2me | Theorems.hex_74.hex_98.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_corank_zero__251072552c80
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_corank_zero__251072552c80
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:54:07.699302+00:00
-- url     : https://prove2.me/theorems/7498a075-413a-51b5-9a89-a16ce93c17dd
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound rk corank zero  251072552c80: P2 M Formalism Main Notions N Pv Local Length Bound rk corank zero  251072552c80
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound rk corank zero  251072552c80 construction uses the P2 M Formalism Main Notions N Pv Local Length Bound rk corank zero  251072552c80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkMultVNonneg.lean#L199-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/RkMultVNonneg.lean#L199-L212

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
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
open Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n] (W : LocWach PD LL O v n)
variable {d : ℕ} {T₁ T₂ : LocLat G Qp LL O} {F : LatHom T₁.L T₂.L} {b : ZMod n → ℕ} {S η m : ℕ}

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_corank_zero__251072552c80 (hE : Formalism.MainNotions.RamifiedCoefficientChains.DcrisExactStrict PD LL) (hC : Formalism.MainNotions.RamifiedCoefficientChains.CrysSubQuot PD LL)
    (hQ : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (hS : Formalism.MainNotions.RamifiedCoefficientChains.SetCS W d T₁ T₂ F b S η m) (hm : m = 0)
    (i : ZMod n) (hi : (i.val + d) % 2 = 1) :
    DcrisL PD T₂.ρ (W.emb i) ≤ FilCris PD T₂.ρ (b i : ℤ) := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«rk_corank_zero₂» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_corank_zero__251072552c80
