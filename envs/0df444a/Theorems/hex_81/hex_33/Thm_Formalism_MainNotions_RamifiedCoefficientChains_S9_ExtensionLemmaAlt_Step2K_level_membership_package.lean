-- Prove2me | Theorems.hex_81.hex_33.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2K_level_membership_package
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2K.level_membership_package
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:46:17.913619+00:00
-- url     : https://prove2.me/theorems/81338b16-9a7b-599d-a03f-6a6b07b49848
-- title:
--   Step2 K: level membership package
-- statement:
--   The Step2 K construction uses the level membership package property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelMembershipPackage.lean#L21-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelMembershipPackage.lean#L21-L66

import Definitions.hex_f0.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusDifferenceIdentity
import Definitions.hex_50.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelMembershipPackage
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2K
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX InI IsTrunc TCase)
open Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2K.level_membership_package [NeZero n] (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (c : ZMod n)
    (M η σ : ℕ) (hu : ∃ u : (LetA O n)ˣ, W.π₀ = (u : LetA O n) * letπ ^ (PD.p - 1))
    (hΔπ : ∀ δ ∈ W.DelF, W.γA δ W.π₀ = W.π₀) (hπ : W.π₀ ∈ W.AΔ) (hM1 : 1 ≤ M)
    (hηM : η ≤ (PD.p - 1) * M) (hZ : TTool2Z W) (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hp : 11 ≤ PD.p)
    (hTC : TCase PD.p 1 M η σ) (hc : IsCrys PD T.ρ)
    (h4 : ∀ x : W.DD T, x ∈ W.φpull T → (letE (c + 1) : LetA O n) • x = x →
      Formalism.MainNotions.LiftingTheory.qp W ^ η • x ∈ W.N T)
    (h5 : ∀ w z : W.DD T, InI W T c w → IsTrunc W T c 1 M η σ w z →
      ∃ x : ↥(W.wachCocyclesDelta T), (x : W.DD T × W.DD T).1 = z ∧ InPN W T M (x : W.DD T × W.DD T).2)
    (w ζφ ζc t Y : W.DD T) (hw : InI W T c w)
    (hgw : W.γ T w - w = (1 : O) • ζφ + (-(((PD.p : ℕ) : O) ^ σ)) • ζc)
    (hY : Y = W.φD T w + t) (hYΔ : ∀ δ ∈ W.DelF, W.γD T δ Y = Y)
    (hφ : DL W T c ζφ ∧ InPN W T M ζφ) (hζc : DL W T c ζc ∧ InPN W T 1 ζc)
    (ht : ∃ t', IsTrZ W T c 1 M η σ ζc t' ∧ ∃ p ∈ pullJ W T c 1, t - t' = fMX W M η • p) :
    ∃ (xc : ↥(W.wachCocyclesDelta T)) (κc : G → T.V) (hκc : κc ∈ latticeCocycles T.L),
      RhoCoc W T c M η σ w κc ∧ W.clK T xc = Submodule.Quotient.mk ⟨κc, hκc⟩ ∧
      DL W T (c + 1) ((xc : W.DD T × W.DD T).1 - ((PD.p : ℕ) : O) ^ σ • Y) ∧
      InPN W T M ((xc : W.DD T × W.DD T).1 - ((PD.p : ℕ) : O) ^ σ • Y) ∧
      InPN W T M (xc : W.DD T × W.DD T).2 := by sorry
