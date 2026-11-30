-- Prove2me | Theorems.hex_58.hex_86.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split__pow_smulA_4b20ba302b36
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Split__pow_smulA_4b20ba302b36
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:19:59.658424+00:00
-- url     : https://prove2.me/theorems/5886eaa1-45e7-5ec3-b6a9-af548ddf399e
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Split  pow smul A 4b20ba302b36: P2 M Formalism Main Notions Unused Slot80 Split  pow smul A 4b20ba302b36
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Split  pow smul A 4b20ba302b36 construction uses the P2 M Formalism Main Notions Unused Slot80 Split  pow smul A 4b20ba302b36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfExactnessAndData.lean#L470-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfExactnessAndData.lean#L470-L476

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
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
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_UnusedSlot80_Split__pow_smulA_4b20ba302b36 (T : LocLat G Qp LL O) (k : ℕ) (a : LetA O n) (x : W.DD T) :
    ((W.φD T) ^ k) (a • x) = (W.φA ^ k) a • ((W.φD T) ^ k) x := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Split».«φpow_smulA» := P2M_Formalism_MainNotions_UnusedSlot80_Split__pow_smulA_4b20ba302b36
