-- Prove2me | Theorems.hex_70.hex_5b.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Split____pow_ac0d9041fc1d
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_Split____pow_ac0d9041fc1d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:03:50.397757+00:00
-- url     : https://prove2.me/theorems/705b6c47-eb50-53ce-8d6f-6770801c8f08
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Split    pow ac0d9041fc1d: P2 M Formalism Main Notions Unused Slot80 Split    pow ac0d9041fc1d
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Split    pow ac0d9041fc1d construction uses the P2 M Formalism Main Notions Unused Slot80 Split    pow ac0d9041fc1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfExactnessAndData.lean#L506-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SplittingOfExactnessAndData.lean#L506-L516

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_Split____pow_ac0d9041fc1d (T : LocLat G Qp LL O) (k : ℕ) (x : W.DD T) :
    W.γ T (((W.φD T) ^ k) x) = ((W.φD T) ^ k) (W.γ T x) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«Split».«γ_φpow» := P2M_Formalism_MainNotions_UnusedSlot80_Split____pow_ac0d9041fc1d
