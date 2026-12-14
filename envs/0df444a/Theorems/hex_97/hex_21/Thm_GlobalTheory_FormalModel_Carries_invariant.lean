-- Prove2me | Theorems.hex_97.hex_21.Thm_GlobalTheory_FormalModel_Carries_invariant
-- name    : GlobalTheory.FormalModel.Carries.invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:15:05.062659+00:00
-- url     : https://prove2.me/theorems/97218ff8-2306-5984-8bae-871be6926e45
-- title:
--   Carries: invariant
-- statement:
--   The Carries construction uses the invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCocycleUnit.lean#L249-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCocycleUnit.lean#L249-L273

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPullbackPow
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPointOfIffThick
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_1f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleUnit
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TorusModel GlobalTheory.TorusCoordPull
open GlobalTheory GlobalTheory.FormalModel
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {ρ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg ρ D D')
variable {I : Ideal R'} {E : DegData R' I} {hE : IsPullDeg ρ D E.toPre} {A' : PolAV (Sp (FractionRing R'))}
  {G' : Over (Sp R')} [GrpObj G'] [IsCommMonObj G'] {Y : Over (Sp R)} [GrpObj Y] {Φ : ∀ T, (T ⟶ Y) ≃ GtPt D T}

theorem GlobalTheory.FormalModel.Carries.invariant (hΦ : Represents Φ) {e : ℕ} {c : GtCoord I E.toPre e G'} {φ}
    (h : Carries hE c (Φ Y (𝟙 Y)) φ) {s : R' →+* R'} (p : IsPullDeg s E.toPre E.toPre) (hp : PullOver hE p)
    {m : (thickObj R' I e G').left ⟶ (thickObj R' I e G').left}
    (hm : c.pG.left ≫ p.e.hom.left ≫ pullback.fst E.toPre.P.A.hom (specOf s) = m ≫ c.pG.left)
    (ht : ∀ x, PMaps p.w (E.toPre.Oφ c.pG x) (E.toPre.Oφ c.pG (p.xe x)) Oinvε (c.t x) (c.t (p.xe x)) m) :
    m ≫ φ = φ := by sorry
