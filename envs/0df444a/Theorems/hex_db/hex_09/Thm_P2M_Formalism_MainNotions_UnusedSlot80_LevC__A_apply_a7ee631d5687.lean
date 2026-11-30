-- Prove2me | Theorems.hex_db.hex_09.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevC__A_apply_a7ee631d5687
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LevC__A_apply_a7ee631d5687
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:05.125383+00:00
-- url     : https://prove2.me/theorems/db09c2b2-33dd-5548-bbb6-c2177b448e22
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Lev C  A apply a7ee631d5687: P2 M Formalism Main Notions Unused Slot80 Lev C  A apply a7ee631d5687
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Lev C  A apply a7ee631d5687 construction uses the P2 M Formalism Main Notions Unused Slot80 Lev C  A apply a7ee631d5687 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LamZero.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LamZero.lean#L24-L24

import Definitions.hex_c7.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_InNOfPiLam
import Definitions.hex_08.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LamZero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.PhiPowers
variable [IsDomain O]

theorem P2M_Formalism_MainNotions_UnusedSlot80_LevC__A_apply_a7ee631d5687 (g : W.Gam) (a : LetA O n) (i : ZMod n) : W.γA g a i = W.γ₀ g (a i) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LevC».«γA_apply» := P2M_Formalism_MainNotions_UnusedSlot80_LevC__A_apply_a7ee631d5687
