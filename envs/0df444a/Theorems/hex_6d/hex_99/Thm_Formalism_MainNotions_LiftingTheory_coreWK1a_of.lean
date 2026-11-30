-- Prove2me | Theorems.hex_6d.hex_99.Thm_Formalism_MainNotions_LiftingTheory_coreWK1a_of
-- name    : Formalism.MainNotions.LiftingTheory.coreWK1a_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:00:25.136394+00:00
-- url     : https://prove2.me/theorems/6d99424b-e94f-5445-b5a0-3896d0bbaad1
-- title:
--   Lifting Theory: core WK1a of
-- statement:
--   The Lifting Theory construction uses the core WK1a of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L3658-L3673
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FrobeniusPowUniformizerFactorisation.lean#L3658-L3673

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
import Theorems.hex_82.hex_81.Thm_Formalism_RepresentationBoundsCohomology_N2_descent_cost_all
import Theorems.hex_b5.hex_d0.Thm_Formalism_RepresentationBoundsCohomology_N2_dual_w_by_letters
import Theorems.hex_c5.hex_24.Thm_Formalism_RepresentationBoundsCohomology_N2_dual_w_by_letters_extended
import Theorems.hex_54.hex_70.Thm_Formalism_RepresentationBoundsCohomology_N2_lagrange_and_w_all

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
open Formalism.RepresentationBoundsCohomology.N2 (GBase GPair IsGen Letters lagrange_and_w_all descent_cost_all dual_w_by_letters dual_w_by_letters_extended cost cW)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]

theorem Formalism.MainNotions.LiftingTheory.coreWK1a_of (W : LocWach PD LL O v n) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (h3 : Formalism.MainNotions.DeltaInvariantLattices.WachLatticeLengthLemma W)
    (e : ℕ) (hK : IntermediateUnramifiedOdd W e) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (Mi hi : ZMod n → ℕ) (hS : Sur W F) (hJ : JumpsLet W T₁ Mi hi) (i : ZMod n)
    (π' u : LetA O n) (hπ : π' = u * letπ ^ ((PD.p - 1) / e)) :
    KillsΔ W F i (π' ^ ⌈((e * Hmax n Mi hi : ℕ) : ℝ) / ((PD.p : ℝ) - 1)⌉₊) := by sorry
