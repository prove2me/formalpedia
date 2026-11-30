-- Prove2me | Theorems.hex_a7.hex_b8.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_dvO_mem_FilS
-- name    : Formalism.MainNotions.UnusedSlot80.UnivC.dvO_mem_FilS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:33:16.084427+00:00
-- url     : https://prove2.me/theorems/a7b880fd-8697-5446-aa45-1cfc56fccba1
-- title:
--   Univ C: dv O mem Fil S
-- statement:
--   The Univ C construction uses the dv O mem Fil S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L230-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeMembershipPolynomialGamma.lean#L230-L247

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.UnusedSlot80.UnivC.dvO_mem_FilS (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (T : LocLat G Qp LL O) (c : ZMod n) (ell s : ℕ)
    (hs : s < ell) {d : ℕ} (b : Fin d → W.DD T)
    (hb : ∀ m, Formalism.MainNotions.LiftingTheory.InNΔi W T (c - (ell : ZMod n)) (b m)) (c₀ : Fin d → O) (u : ℤ)
    (hj : ∀ τ, Formalism.MainNotions.LiftingTheory.Over W τ (c - (s : ZMod n)) → ∀ a, IsJumpV PD T.ρ τ a → u ≤ a) :
    Formalism.MainNotions.ArcLiftingSetup.dvO W T ell b c₀ ∈ Formalism.MainNotions.ArcLiftingSetup.FilS W T c s u := by sorry
