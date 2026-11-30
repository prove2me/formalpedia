-- Prove2me | Theorems.hex_d2.hex_7f.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS___prod_fb8761bbec19
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS___prod_fb8761bbec19
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:52:36.315874+00:00
-- url     : https://prove2.me/theorems/d27f902b-d987-5450-a82f-37649ec88c0b
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series GS   prod fb8761bbec19: P2 M Formalism Main Notions N Frobenius Power Series GS   prod fb8761bbec19
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series GS   prod fb8761bbec19 construction uses the P2 M Formalism Main Notions N Frobenius Power Series GS   prod fb8761bbec19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/GammaPi0EqPi0MulUnit.lean#L330-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/GammaPi0EqPi0MulUnit.lean#L330-L336

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W}

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS___prod_fb8761bbec19 (r : ℕ → LetA O n) (hγ : ∀ t, W.γA W.gam (ps W t) = r t * ps W t) (e : ℕ)
    (k : ℕ → ℕ) :
    W.γA W.gam (∏ s ∈ Finset.range e, ps W s ^ k s) =
      (∏ s ∈ Finset.range e, r s ^ k s) * ∏ s ∈ Finset.range e, ps W s ^ k s := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«GS».«γ_prod» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS___prod_fb8761bbec19
