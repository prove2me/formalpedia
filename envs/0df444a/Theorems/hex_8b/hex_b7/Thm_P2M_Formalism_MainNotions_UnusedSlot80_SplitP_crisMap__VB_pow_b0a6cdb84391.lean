-- Prove2me | Theorems.hex_8b.hex_b7.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SplitP_crisMap__VB_pow_b0a6cdb84391
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_SplitP_crisMap__VB_pow_b0a6cdb84391
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:23:03.893244+00:00
-- url     : https://prove2.me/theorems/8bb774a5-ef7c-570b-a31a-bcfb4ecd673c
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Split P cris Map  VB pow b0a6cdb84391: P2 M Formalism Main Notions Unused Slot80 Split P cris Map  VB pow b0a6cdb84391
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Split P cris Map  VB pow b0a6cdb84391 construction uses the P2 M Formalism Main Notions Unused Slot80 Split P cris Map  VB pow b0a6cdb84391 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FilCrisTriv.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FilCrisTriv.lean#L33-L40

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_SplitP_crisMap__VB_pow_b0a6cdb84391 (s : ℕ) (z : V ⊗[Qp] B) :
    crisMap B f (((φVB PD (LL := LL) (V := V)) ^ s) z) =
      ((φVB PD (LL := LL) (V := V')) ^ s) (crisMap B f z) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«SplitP».«crisMap_φVB_pow» := P2M_Formalism_MainNotions_UnusedSlot80_SplitP_crisMap__VB_pow_b0a6cdb84391
