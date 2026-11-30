-- Prove2me | Theorems.hex_6a.hex_75.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_linInd___pow_ee705bff1fcb
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_SatPW_linInd___pow_ee705bff1fcb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:19:31.533292+00:00
-- url     : https://prove2.me/theorems/6a7595c7-8f50-5fee-bad9-91b777863e9d
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Sat PW lin Ind   pow ee705bff1fcb: P2 M Formalism Main Notions Unused Slot80 Sat PW lin Ind   pow ee705bff1fcb
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Sat PW lin Ind   pow ee705bff1fcb construction uses the P2 M Formalism Main Notions Unused Slot80 Sat PW lin Ind   pow ee705bff1fcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationPullbackOfRingCondition.lean#L74-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationPullbackOfRingCondition.lean#L74-L131

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_SatPW_linInd___pow_ee705bff1fcb (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (hs : W.s = 1) {r : ℕ}
    (b : Fin r → W.DD T) (hb : ∀ j, b j ∈ W.NΔ T)
    (huniq : ∀ x ∈ W.N T, ∃! a : Fin r → LetA O n, x = ∑ j, a j • b j)
    (hq : IsUnit (algebraMap (LetA O n) W.EE W.q)) (e : ℕ) :
    LinearIndependent W.EE (fun j => ((W.φD T) ^ e) (b j)) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«SatPW».«linInd_φ_pow» := P2M_Formalism_MainNotions_UnusedSlot80_SatPW_linInd___pow_ee705bff1fcb
