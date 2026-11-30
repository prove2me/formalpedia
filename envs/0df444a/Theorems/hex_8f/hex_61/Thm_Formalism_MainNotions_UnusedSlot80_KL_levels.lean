-- Prove2me | Theorems.hex_8f.hex_61.Thm_Formalism_MainNotions_UnusedSlot80_KL_levels
-- name    : Formalism.MainNotions.UnusedSlot80.KL.levels
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:02:31.361832+00:00
-- url     : https://prove2.me/theorems/8f61ea20-c544-5b88-8a1b-4201c4b05465
-- title:
--   KL: levels
-- statement:
--   The KL construction uses the levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean#L431-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean#L431-L484

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE

theorem Formalism.MainNotions.UnusedSlot80.KL.levels (hU : PsUnitE W) (hC : PsCoprime W) (hG : LevGrad W) (hS : PsStable W)
    (hπ : W.π₀ ∈ W.AΔ) (ell : ℕ) (JS : Finset ℤ) (a : ZMod n) (α : ℕ → ℤ) (s : ℕ) (hs : s < ell)
    (f : W.EE) (hf : InId W a ell α f) :
    (α s ∈ JS → α s ≠ 0 →
      ∃ κ : ℕ, InId W a ell (Function.update α s (α s + 1)) (lE W κ * PPγ W ell JS f)) ∧
    (α s = 0 →
      ∃ κ : ℕ, InId W a ell (Function.update α s 1) (lE W κ * PPγ W ell JS (W.γE W.gam f - f))) ∧
    (∀ N : ℕ, ∃ κ : ℕ, InId W a ell (Function.update α s (α s + N))
      (lE W κ * Polynomial.aeval ((W.γE W.gam).toLinearMap : Module.End O W.EE)
        (∏ i ∈ Finset.Ico (α s) (α s + N), (Polynomial.X ^ (PD.p ^ ell) -
          Polynomial.C (((W.χΓ W.gam) ^ (i * (PD.p : ℤ) ^ ell) : Oˣ) : O))) f)) := by sorry
