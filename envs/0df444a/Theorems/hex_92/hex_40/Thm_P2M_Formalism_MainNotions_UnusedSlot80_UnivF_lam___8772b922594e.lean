-- Prove2me | Theorems.hex_92.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lam___8772b922594e
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lam___8772b922594e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:39:41.845024+00:00
-- url     : https://prove2.me/theorems/924061fd-da1b-5d6e-b620-bec11ce2d58e
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Univ F lam   8772b922594e: P2 M Formalism Main Notions Unused Slot80 Univ F lam   8772b922594e
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Univ F lam   8772b922594e construction uses the P2 M Formalism Main Notions Unused Slot80 Univ F lam   8772b922594e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L1210-L1223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/UniversalGeneralOfRestriction.lean#L1210-L1223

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lam___8772b922594e (hS : Formalism.MainNotions.UnusedSlot80.KL.PsStable W) (A : ArcP n) (a : ZMod n) (e : ℕ) :
    ∃ w ∈ W.AΔ, ∃ w' ∈ W.AΔ, w' * w = 1 ∧ W.γA W.gam (abelian₂ W A a e) = w * abelian₂ W A a e := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«UnivF».«lam_γ» := P2M_Formalism_MainNotions_UnusedSlot80_UnivF_lam___8772b922594e
