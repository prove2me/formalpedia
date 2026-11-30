-- Prove2me | Theorems.hex_aa.hex_63.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_relay_first
-- name    : Formalism.MainNotions.UnusedSlot80.PhiPowers.relay_first
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:53:10.268405+00:00
-- url     : https://prove2.me/theorems/aa63aba2-291e-5b00-963b-1e783760cf12
-- title:
--   Phi Powers: relay first
-- statement:
--   The Phi Powers construction uses the relay first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L226-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L226-L273

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.PhiPowers
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.UnusedSlot80.PhiPowers.relay_first (hs : W.s = 1) (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)))
    (h5 : ∀ (T : LocLat G Qp LL O) (M h : ZMod n → ℕ), IsCrys PD T.ρ →
      Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h → Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h)
    (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (hA : A.OK) (c : ZMod n) (hc : c ∈ A.cuts) (T : LocLat G Qp LL O)
    (hT : Formalism.MainNotions.ArcLiftingSetup.Win W A T) :
    ∀ y ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c A.j,
      Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (A.j : ZMod n)) (W.π₀ ^ A.M PD.p)
        (Formalism.MainNotions.LiftingTheory.JJ W A.j (2 * A.G₀) (A.M PD.p) • y) ∧
      Formalism.MainNotions.ArcLiftingSetup.InFNc W T (c + (A.j : ZMod n)) 1
        ((∏ s ∈ Finset.range A.j, Formalism.MainNotions.ArcLiftingSetup.ps W s ^ A.G₀) • y) := by sorry
