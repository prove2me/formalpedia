-- Prove2me | Theorems.hex_4a.hex_cf.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lin_gadd
-- name    : Formalism.MainNotions.UnusedSlot80.Relay2.lin_gadd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:09:51.298279+00:00
-- url     : https://prove2.me/theorems/4acf81be-44d8-58e2-ba8f-fb0bb7fe3f29
-- title:
--   Relay2: lin gadd
-- statement:
--   The Relay2 construction uses the lin gadd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L463-L467
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L463-L467

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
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
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

theorem Formalism.MainNotions.UnusedSlot80.Relay2.lin_gadd (L : A) (k₁ k₂ k₁' k₂' σ : ℕ) (τ₁ τ₂ p₁ p₂ : M) :
    L ^ (k₁' + k₂') • (L ^ (k₁ + k₂) • (τ₁ + τ₂) - L ^ σ • (L ^ k₂ • p₁ + L ^ k₁ • p₂)) =
      L ^ (k₂' + k₂) • (L ^ k₁' • (L ^ k₁ • τ₁ - L ^ σ • p₁)) +
        L ^ (k₁' + k₁) • (L ^ k₂' • (L ^ k₂ • τ₂ - L ^ σ • p₂)) := by sorry
