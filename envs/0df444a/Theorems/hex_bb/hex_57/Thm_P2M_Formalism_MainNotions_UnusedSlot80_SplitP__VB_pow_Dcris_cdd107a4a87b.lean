-- Prove2me | Theorems.hex_bb.hex_57.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SplitP__VB_pow_Dcris_cdd107a4a87b
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_SplitP__VB_pow_Dcris_cdd107a4a87b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:30:44.553135+00:00
-- url     : https://prove2.me/theorems/bb572117-7a04-54f7-b36c-9dd72c5797cf
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Split P  VB pow Dcris cdd107a4a87b: P2 M Formalism Main Notions Unused Slot80 Split P  VB pow Dcris cdd107a4a87b
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Split P  VB pow Dcris cdd107a4a87b construction uses the P2 M Formalism Main Notions Unused Slot80 Split P  VB pow Dcris cdd107a4a87b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FilCrisTriv.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FilCrisTriv.lean#L55-L61

import Definitions.hex_b7.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_StrictSesLetter
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_a7.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_FilCrisTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SplitP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.TruncatedSeriesCountingBounds
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
variable {V V' : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
    {ρ : Representation LL G V} (f : V →ₗ[LL] V')

theorem P2M_Formalism_MainNotions_UnusedSlot80_SplitP__VB_pow_Dcris_cdd107a4a87b (s : ℕ) {z : V ⊗[Qp] B} (hz : z ∈ Dcris PD ρ) :
    ((φVB PD (LL := LL) (V := V)) ^ s) z ∈ Dcris PD ρ := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«SplitP».«φVB_pow_Dcris» := P2M_Formalism_MainNotions_UnusedSlot80_SplitP__VB_pow_Dcris_cdd107a4a87b
