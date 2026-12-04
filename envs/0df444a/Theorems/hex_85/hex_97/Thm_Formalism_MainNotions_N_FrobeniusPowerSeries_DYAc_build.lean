-- Prove2me | Theorems.hex_85.hex_97.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAc_build
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.DYAc.build
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:26:26.148132+00:00
-- url     : https://prove2.me/theorems/8597ba90-7cf0-5dbc-864c-d312e693132d
-- title:
--   DYAc: build
-- statement:
--   The DYAc construction uses the build property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulOMem.lean#L52-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulOMem.lean#L52-L269

import Definitions.hex_28.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QALetterNe
import Definitions.hex_56.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Imports
import Definitions.hex_c8.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulOMem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.DYAc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [FiniteDimensional Qp LL]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.DYAc.build [IsDomain O] (W : LocWach PD LL O v n) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W)
    (hR : Formalism.MainNotions.N.FrobeniusPowerSeries.GS.RD W) (hH : Formalism.MainNotions.LiftingTheory.coreH W)
    (hOv : ∀ x : LL, 0 ≤ v x → ∃ y : O, algebraMap O LL y = x)
    (hinj : Function.Injective (algebraMap O LL))
    {T : LocLat G Qp LL O} (hT : IsCrys PD T.ρ) (i : ZMod n) {d : ℕ} (b₁ : Fin d → W.DD T)
    (sol₁ : Fin d → ℕ → Fin d → LL) (hb₁ : IsHor W T i b₁ sol₁) (n₁ : W.DD T)
    (hn₁ : Formalism.MainNotions.LiftingTheory.InNΔi W T i n₁) (Bq : ℕ) (hBq : 1 ≤ Bq) (hl5 : 5 ≤ PD.p) :
    ∃ (c₀ : Fin d → O) (z₁ : W.DD T) (R₀ σ₁ κ₁ : ℕ) (yy : ℕ → Fin d → O) (X₁ x₁ y₁ Z : W.DD T),
      Formalism.MainNotions.LiftingTheory.InNΔi W T i z₁ ∧ n₁ = Formalism.MainNotions.LiftingTheory.vecB W T b₁ c₀ + W.π₀ • z₁ ∧
      Bq ≤ (PD.p - 1) * R₀ ∧ 1 ≤ R₀ ∧ ((σ₁ : ℝ) ≤ (Bq : ℝ) / ((PD.p : ℝ) - 1) + 1) ∧
      (∀ r < R₀, ∀ m, algebraMap O LL (yy r m) = (PD.p : LL) ^ κ₁ * ∑ k, algebraMap O LL (c₀ k) * sol₁ k r m) ∧
      X₁ = ∑ r ∈ Finset.range R₀, W.π₀ ^ r • Formalism.MainNotions.LiftingTheory.vecB W T b₁ (yy r) ∧
      Formalism.MainNotions.LiftingTheory.InNΔi W T i X₁ ∧ Formalism.MainNotions.LiftingTheory.InNΔi W T i x₁ ∧ W.γ T X₁ - X₁ = W.π₀ ^ R₀ • x₁ ∧
      InFP W T i 1 1 y₁ ∧ InFP W T i 1 1 Z ∧
      lA W ^ κ₁ • y₁ + (W.π₀ * qA W ^ Bq) • Z = lA W ^ σ₁ • W.φD T X₁ := by sorry
