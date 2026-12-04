-- Prove2me | Theorems.hex_52.hex_fb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF_repVV___ec0b8dfd78ec
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UnivF_repVV___ec0b8dfd78ec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:39:25.207726+00:00
-- url     : https://prove2.me/theorems/52fbf5a5-f7e1-5c3b-84b0-f8f6a5fbe610
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Univ F rep VV   ec0b8dfd78ec: P2 M Formalism Main Notions Unused Slot80 Univ F rep VV   ec0b8dfd78ec
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Univ F rep VV   ec0b8dfd78ec construction uses the P2 M Formalism Main Notions Unused Slot80 Univ F rep VV   ec0b8dfd78ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L1100-L1166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L1100-L1166

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
variable {T b sol}

theorem P2M_Formalism_MainNotions_UnusedSlot80_UnivF_repVV___ec0b8dfd78ec {c' : ZMod n} {e M : ℕ} {Λ : LetA O n}
    (hsol : ∀ k, Formalism.MainNotions.LiftingTheory.IsSol W T c' b 0 (sol k))
    (hJJ : ∀ x', Formalism.MainNotions.LiftingTheory.InNΔi W T c' x' →
      InFP W T c' e (W.π₀ * Λ ^ 2) (((W.φD T) ^ e) (W.π₀ ^ M • x')))
    {w w' : LetA O n} (hw : w ∈ W.AΔ) (hw' : w' ∈ W.AΔ) (hww : w' * w = 1)
    (hΛ : W.γA W.gam Λ = w * Λ)
    (hπΛ : ∃ u, W.γA W.gam (W.π₀ * Λ ^ 2) = u * (W.π₀ * Λ ^ 2) ∧ u ∈ W.AΔ)
    {x : W.DD T} {f : Fin d → W.EE} (h : RepVV W T c' e M Λ b sol x f) :
    RepVV W T c' e M Λ b sol (W.γ T x) (fun k => W.γE W.gam (f k)) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UnivF».«repVV_γ» := P2M_Formalism_MainNotions_UnusedSlot80_UnivF_repVV___ec0b8dfd78ec
