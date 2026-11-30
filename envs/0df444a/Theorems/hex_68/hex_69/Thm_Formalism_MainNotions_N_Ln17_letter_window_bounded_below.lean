-- Prove2me | Theorems.hex_68.hex_69.Thm_Formalism_MainNotions_N_Ln17_letter_window_bounded_below
-- name    : Formalism.MainNotions.N.Ln17.letter_window_bounded_below
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:03:54.166516+00:00
-- url     : https://prove2.me/theorems/6869481c-ff30-50e4-bd3d-a2cf50603336
-- title:
--   Ln17: letter window bounded below
-- statement:
--   The Ln17 construction uses the letter window bounded below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LetterWindowBoundedBelow.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LetterWindowBoundedBelow.lean#L24-L37

import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_6c.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaLiftAlongArc
import Definitions.hex_92.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SectionInIdealOfLevels
import Definitions.hex_5f.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LetterWindowBoundedBelow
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

theorem Formalism.MainNotions.N.Ln17.letter_window_bounded_below (ty : Formalism.MainNotions.LocalTheoryWindows.LT) (G₁ S₁ η₁ : ℕ) :
    ∃ U : ℤ, ∀ x ∈ ty.win G₁ S₁ η₁, U ≤ x := by sorry
