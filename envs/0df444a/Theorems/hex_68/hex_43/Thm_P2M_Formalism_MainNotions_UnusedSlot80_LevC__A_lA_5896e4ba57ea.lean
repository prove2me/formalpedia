-- Prove2me | Theorems.hex_68.hex_43.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevC__A_lA_5896e4ba57ea
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LevC__A_lA_5896e4ba57ea
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:12:36.955454+00:00
-- url     : https://prove2.me/theorems/6843f156-5572-52b6-9ef2-50b43d3c52a2
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Lev C  A l A 5896e4ba57ea: P2 M Formalism Main Notions Unused Slot80 Lev C  A l A 5896e4ba57ea
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Lev C  A l A 5896e4ba57ea construction uses the P2 M Formalism Main Notions Unused Slot80 Lev C  A l A 5896e4ba57ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InNOfPiLam.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InNOfPiLam.lean#L38-L39

import Definitions.hex_d3.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecOfP
import Definitions.hex_c7.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_InNOfPiLam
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

theorem P2M_Formalism_MainNotions_UnusedSlot80_LevC__A_lA_5896e4ba57ea (t : ℕ) : W.φA (lA W ^ t) = lA W ^ t := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LevC».«φA_lA» := P2M_Formalism_MainNotions_UnusedSlot80_LevC__A_lA_5896e4ba57ea
