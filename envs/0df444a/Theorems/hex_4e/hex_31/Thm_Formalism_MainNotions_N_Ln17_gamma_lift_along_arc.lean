-- Prove2me | Theorems.hex_4e.hex_31.Thm_Formalism_MainNotions_N_Ln17_gamma_lift_along_arc
-- name    : Formalism.MainNotions.N.Ln17.gamma_lift_along_arc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:51:08.341325+00:00
-- url     : https://prove2.me/theorems/4e31880e-b0fe-5634-aef9-654c44deb75e
-- title:
--   Ln17: gamma lift along arc
-- statement:
--   The Ln17 construction uses the gamma lift along arc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/GammaLiftAlongArc.lean#L22-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/GammaLiftAlongArc.lean#L22-L109

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_6c.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaLiftAlongArc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.Ln17.gamma_lift_along_arc [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hArc : ArcCore W)
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀
      (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O)))
    (hS : Formalism.MainNotions.UnusedSlot80.KL.PsStable W)
    (hP : ∃ u ∈ W.AΔ, W.γA W.gam W.π₀ = W.π₀ * u)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5 : 5 ≤ PD.p) (A : ArcP n) (hA : A.OK) (c : ZMod n) (hc : c ∈ A.cuts)
    (e : ℕ) (hje : A.j ≤ e) (hel : e ≤ A.len c) (T : LocLat G Qp LL O) (hT : Win W A T)
    (d : ℕ) (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
    (hhor : IsHor W T (c - ((A.len c : ℕ) : ZMod n)) b sol)
    (f : Fin d → W.EE)
    (hf : ∀ k, InFr W (c - ((A.len c : ℕ) : ZMod n) + (e : ZMod n)) 1
      (abelian₂ W A (c - ((A.len c : ℕ) : ZMod n) + (e : ZMod n)) e) (f k))
    (hinv : InvNL W T (c - ((A.len c : ℕ) : ZMod n) + (e : ZMod n)) e
      (abelian₂ W A (c - ((A.len c : ℕ) : ZMod n) + (e : ZMod n)) e) b f) :
    ∃ u, InI W T (c - ((A.len c : ℕ) : ZMod n) + (e : ZMod n)) u ∧
      InFP W T (c - ((A.len c : ℕ) : ZMod n)) e 1
        (abelian₂ W A (c - ((A.len c : ℕ) : ZMod n) + (e : ZMod n)) e • u) ∧
      RepVV W T (c - ((A.len c : ℕ) : ZMod n)) e (A.M PD.p)
        (abelian₂ W A (c - ((A.len c : ℕ) : ZMod n) + (e : ZMod n)) e) b sol u
        (fun k => lE W (A.σ PD.p) * f k) := by sorry
