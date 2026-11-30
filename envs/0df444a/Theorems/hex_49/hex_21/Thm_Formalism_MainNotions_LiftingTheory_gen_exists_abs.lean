-- Prove2me | Theorems.hex_49.hex_21.Thm_Formalism_MainNotions_LiftingTheory_gen_exists_abs
-- name    : Formalism.MainNotions.LiftingTheory.gen_exists_abs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:01:44.466129+00:00
-- url     : https://prove2.me/theorems/49216e5f-6c86-5bab-9039-47e9b4359f27
-- title:
--   Lifting Theory: gen exists abs
-- statement:
--   The Lifting Theory construction uses the gen exists abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L2933-L2941
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L2933-L2941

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
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {H : LocHW l P}

theorem Formalism.MainNotions.LiftingTheory.gen_exists_abs (hl : l ≠ 2) {Γ : Type} [CommGroup Γ] (ψ : Γ →* ℤ_[l]ˣ)
    (hψ : Function.Injective ψ) (S : Finset Γ) (hS : ∀ g, g ∈ S ↔ ∃ k : ℕ, 0 < k ∧ g ^ k = 1)
    (hcard : S.card = l - 1) (γ : Γ) (hγ : PadicInt.valuation (((ψ γ : ℤ_[l]ˣ) : ℤ_[l]) - 1) = 1) :
    ∃ g : Γ, Formalism.RepresentationBoundsCohomology.N2.IsGen l (ψ g) := by sorry
