-- Prove2me | Theorems.hex_94.hex_29.Thm_Formalism_MainNotions_UnusedSlot80_LevE_smulS_congr_lt
-- name    : Formalism.MainNotions.UnusedSlot80.LevE.smulS_congr_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:30.891138+00:00
-- url     : https://prove2.me/theorems/9429337c-1ef1-5225-a77b-8e0b0a6d5cf5
-- title:
--   Lev E: smul S congr lt
-- statement:
--   The Lev E construction uses the smul S congr lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelOneUniformizerCoeffVanish.lean#L314-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelOneUniformizerCoeffVanish.lean#L314-L320

import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
import Definitions.hex_30.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemOfExp
import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevE
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B))
variable {W levB}
variable [IsDomain O]
omit [IsDomain O]

theorem Formalism.MainNotions.UnusedSlot80.LevE.smulS_congr_lt {V : Type} [AddCommGroup V] [Module LL V] {m : ℤ} {F F' : ℤ → V} (hF : LB m F)
    (hF' : LB m F') (g : PowerSeries LL) (N : ℤ) (h : ∀ k < N, F k = F' k) :
    ∀ r < N, smulS g F r = smulS g F' r := by sorry
