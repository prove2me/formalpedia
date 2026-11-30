-- Prove2me | Theorems.hex_9f.hex_a0.Thm_Formalism_MainNotions_UnusedSlot80_LevC_exists_smul_pow_eq_sum_of_inFNc
-- name    : Formalism.MainNotions.UnusedSlot80.LevC.exists_smul_pow_eq_sum_of_inFNc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:17:39.74413+00:00
-- url     : https://prove2.me/theorems/9fa0483b-7445-5b20-8e98-3519a9b4b3cd
-- title:
--   Lev C: exists smul pow eq sum of in FNc
-- statement:
--   The Lev C construction uses the exists smul pow eq sum of in FNc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsSmulPowEqSumOfInFNc.lean#L48-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsSmulPowEqSumOfInFNc.lean#L48-L79

import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_70.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsSmulPowEqSumOfInFNc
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
variable [IsDomain O] [NeZero n]
variable {W}

theorem Formalism.MainNotions.UnusedSlot80.LevC.exists_smul_pow_eq_sum_of_inFNc (C : Ctx W) (T : LocLat G Qp LL O) (A : ArcP n) (hA : A.OK) (hT : Win W A T) (a : ZMod n)
    (N₁ : ℕ) (hN₁ : Hw A.G₀ A.S A.η (A.ty (a + 1)) ≤ N₁) (x : W.DD T) (hx : InFNc W T (a + 1) 1 x) :
    ∃ (r : ℕ) (bb : Fin r → W.DD T) (β : Fin r → LetA O n), (∀ j, Formalism.MainNotions.LiftingTheory.InNΔi W T a (bb j)) ∧
      (∀ j, β j ∈ W.AΔ) ∧ ps W 0 ^ N₁ • x = ∑ j, β j • W.φD T (bb j) := by sorry
