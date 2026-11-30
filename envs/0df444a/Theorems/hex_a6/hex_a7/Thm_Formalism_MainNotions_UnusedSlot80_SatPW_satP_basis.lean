-- Prove2me | Theorems.hex_a6.hex_a7.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_satP_basis
-- name    : Formalism.MainNotions.UnusedSlot80.SatPW.satP_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:53:10.229484+00:00
-- url     : https://prove2.me/theorems/a6a79f2d-ed6c-520f-8d8e-df0f4de02a59
-- title:
--   Sat PW: sat P basis
-- statement:
--   The Sat PW construction uses the sat P basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationPullbackOfRingCondition.lean#L190-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationPullbackOfRingCondition.lean#L190-L235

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

theorem Formalism.MainNotions.UnusedSlot80.SatPW.satP_basis (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0) (T : LocLat G Qp LL O)
    {r : ℕ} (b : Fin r → W.DD T) (hb : ∀ j, b j ∈ W.NΔ T)
    (hΔ : ∀ x ∈ W.NΔ T, ∃ a : Fin r → LetA O n, (∀ j, a j ∈ W.AΔ) ∧ x = ∑ j, a j • b j)
    (c : ZMod n) (e : ℕ) (hli : LinearIndependent W.EE (fun j => ((W.φD T) ^ e) (b j)))
    {f f' : LetA O n} (hf : UPi PD.p f) (hf' : UPi PD.p f') (x : W.DD T)
    (hx : Formalism.MainNotions.ArcLiftingSetup.InFP W T c e 1 (f' • x)) (k : ℕ) (z : W.DD T)
    (hz : z ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c e) (hk : ((PD.p : ℕ) : LetA O n) ^ k • x = f • z) :
    Formalism.MainNotions.ArcLiftingSetup.InFP W T c e f x := by sorry
