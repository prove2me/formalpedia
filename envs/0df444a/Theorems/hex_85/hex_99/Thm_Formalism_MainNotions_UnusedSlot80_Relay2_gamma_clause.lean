-- Prove2me | Theorems.hex_85.hex_99.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_gamma_clause
-- name    : Formalism.MainNotions.UnusedSlot80.Relay2.gamma_clause
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:09:47.15079+00:00
-- url     : https://prove2.me/theorems/8599c93a-ddcb-5b55-9e39-bc6edf112ef3
-- title:
--   Relay2: gamma clause
-- statement:
--   The Relay2 construction uses the gamma clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1019-L1083
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L1019-L1083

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
noncomputable section
open Classical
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

theorem Formalism.MainNotions.UnusedSlot80.Relay2.gamma_clause (T : LocLat G Qp LL O) (hC : Ctx W T) (hSAT : Formalism.MainNotions.ArcLiftingSetup.SATcore W)
    (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hT : IsCrys PD T.ρ) (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (c : ZMod n)
    (hM : 2 * A.G₀ ≤ (PD.p - 1) * A.M PD.p)
    (hfirst : ∀ y ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c A.j,
      Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (A.j : ZMod n)) (W.π₀ ^ A.M PD.p)
        (Formalism.MainNotions.LiftingTheory.JJ W A.j (2 * A.G₀) (A.M PD.p) • y) ∧
      Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (A.j : ZMod n)) 1 ((∏ s ∈ Finset.range A.j, Formalism.MainNotions.ArcLiftingSetup.ps W s ^ A.G₀) • y))
    {w τ : W.DD T} (hw : Formalism.MainNotions.ArcLiftingSetup.InI W T c w) (hτ : τ ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c A.j)
    (hG : Good W T c A.j (2 * A.G₀) (A.M PD.p) (A.σ PD.p) w τ) :
    Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (A.j : ZMod n)) (W.π₀ ^ A.M PD.p)
      (W.γ T (Formalism.MainNotions.ArcLiftingSetup.lA W ^ (A.σ PD.p) • ((W.φD T) ^ A.j) w - τ) -
        (Formalism.MainNotions.ArcLiftingSetup.lA W ^ (A.σ PD.p) • ((W.φD T) ^ A.j) w - τ)) := by sorry
