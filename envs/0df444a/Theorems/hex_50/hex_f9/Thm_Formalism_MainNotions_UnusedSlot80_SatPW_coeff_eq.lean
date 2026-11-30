-- Prove2me | Theorems.hex_50.hex_f9.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_coeff_eq
-- name    : Formalism.MainNotions.UnusedSlot80.SatPW.coeff_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:05:35.992904+00:00
-- url     : https://prove2.me/theorems/50f90c67-71e3-4a0c-9436-2c9c01e46009
-- title:
--   Sat PW: coeff eq
-- statement:
--   The Sat PW construction uses the coeff eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationPullbackOfRingCondition.lean#L177-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationPullbackOfRingCondition.lean#L177-L188

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatPW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers Formalism.MainNotions.UnusedSlot80.SatW
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.UnusedSlot80.SatPW.coeff_eq (T : LocLat G Qp LL O) {r : ℕ} (b : Fin r → W.DD T) (c : ZMod n) (e : ℕ)
    (hli : LinearIndependent W.EE (fun j => ((W.φD T) ^ e) (b j))) (g g' : Fin r → LetA O n)
    (h : ∑ j, g j • ((W.φD T) ^ e) ((letE c : LetA O n) • b j) =
      ∑ j, g' j • ((W.φD T) ^ e) ((letE c : LetA O n) • b j)) (j : Fin r) :
    g j * letE (c + (e : ZMod n)) = g' j * letE (c + (e : ZMod n)) := by sorry
