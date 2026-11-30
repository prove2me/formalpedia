-- Prove2me | Theorems.hex_8f.hex_e8.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound__VB_inj_723a7ff7b604
-- name    : P2M_Formalism_MainNotions_N_Pv_LocalLengthBound__VB_inj_723a7ff7b604
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:04:17.916367+00:00
-- url     : https://prove2.me/theorems/8fe834bf-a400-434b-b897-73cea4e8a17f
-- title:
--   P2 M Formalism Main Notions N Pv Local Length Bound  VB inj 723a7ff7b604: P2 M Formalism Main Notions N Pv Local Length Bound  VB inj 723a7ff7b604
-- statement:
--   The P2 M Formalism Main Notions N Pv Local Length Bound  VB inj 723a7ff7b604 construction uses the P2 M Formalism Main Notions N Pv Local Length Bound  VB inj 723a7ff7b604 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/IndepPhiCmp.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/IndepPhiCmp.lean#L22-L30

import Mathlib
import Definitions.hex_cc.hex_f6.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_HasSubstPi0Series
import Definitions.hex_0d.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepPhiCmp
import Theorems.hex_a0.hex_71.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcF__VB_inj_5aeb14d3b3f7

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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem P2M_Formalism_MainNotions_N_Pv_LocalLengthBound__VB_inj_723a7ff7b604 : Function.Injective (φVB PD (LL := LL) (V := V)) := by sorry

alias «Formalism».«MainNotions».«N».«Pv».«LocalLengthBound».«φVB_inj» := P2M_Formalism_MainNotions_N_Pv_LocalLengthBound__VB_inj_723a7ff7b604
