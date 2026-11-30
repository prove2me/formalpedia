-- Prove2me | Theorems.hex_bc.hex_5d.Thm_Formalism_MainNotions_LiftingTheory_coreH_of_parts
-- name    : Formalism.MainNotions.LiftingTheory.coreH_of_parts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:01:16.519841+00:00
-- url     : https://prove2.me/theorems/bc5d28bb-e92e-5094-9732-441fc26e4b8b
-- title:
--   Lifting Theory: core H of parts
-- statement:
--   The Lifting Theory construction uses the core H of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L1163-L1178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L1163-L1178

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.LiftingTheory.coreH_of_parts (W : LocWach PD LL O v n)
    (h1 : CaseA W → ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ i : ZMod n,
      ∀ (r : ℕ) (x : W.DD T), InNΔi W T i x → ∃ x', InNΔi W T i x' ∧
        W.γ T (W.π₀ ^ r • x) - W.π₀ ^ r • x =
          (u₁ W ^ r - 1) • (W.π₀ ^ r • x) + W.π₀ ^ (r + 1) • x')
    (h2 : CaseA W → ∀ r : ℕ, 1 ≤ r →
      v (algebraMap O LL (u₁ W ^ r - 1)) = ((1 + padicValNat PD.p r : ℕ) : WithTop ℚ))
    (h3 : CaseA W → ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ i : ZMod n,
      ∀ (d : ℕ) (b : Fin d → W.DD T), IsFrameΔ W T i b →
      ∀ z : W.DD T, (∃ z', InNΔi W T i z' ∧ z = W.π₀ • z') → ∀ c₀ : Fin d → O,
        (∃ c : ℕ → Fin d → LL, IsSol W T i b z c ∧ c 0 = fun m => algebraMap O LL (c₀ m)) ∧
        ∀ c : ℕ → Fin d → LL, IsSol W T i b z c → c 0 = (fun m => algebraMap O LL (c₀ m)) →
          ∀ r m, Bd W r (c r m))
    (h4 : ∀ r : ℕ, ((r + padicValNat PD.p r.factorial : ℕ) : ℚ) ≤ r * PD.p / ((PD.p : ℚ) - 1)) :
    coreH W := by sorry
