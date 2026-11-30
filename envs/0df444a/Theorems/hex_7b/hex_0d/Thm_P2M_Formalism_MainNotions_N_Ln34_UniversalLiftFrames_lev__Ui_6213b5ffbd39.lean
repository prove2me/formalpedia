-- Prove2me | Theorems.hex_7b.hex_0d.Thm_P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_lev__Ui_6213b5ffbd39
-- name    : P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_lev__Ui_6213b5ffbd39
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:03:45.862737+00:00
-- url     : https://prove2.me/theorems/7b0d210a-be96-5562-b846-31ac3f9bb691
-- title:
--   P2 M Formalism Main Notions N Ln34 Universal Lift Frames lev  Ui 6213b5ffbd39: P2 M Formalism Main Notions N Ln34 Universal Lift Frames lev  Ui 6213b5ffbd39
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Universal Lift Frames lev  Ui 6213b5ffbd39 construction uses the P2 M Formalism Main Notions N Ln34 Universal Lift Frames lev  Ui 6213b5ffbd39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LevConstOfEv.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LevConstOfEv.lean#L56-L58

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_c1.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevConstOfEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (c : ZMod n) (ζ : LL) (Eπ : LetA O n) (h' : ℕ)
variable {W c ζ Eπ h'}

theorem P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_lev__Ui_6213b5ffbd39 (h0 : constantCoeff (W.lev c ζ Eπ) = 0) (h1 : coeff 1 (W.lev c ζ Eπ) ≠ 0) :
    W.lev c ζ (Eπ ^ h') * Ui W c ζ Eπ h' = X ^ h' := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«UniversalLiftFrames».«levΛ_Ui» := P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_lev__Ui_6213b5ffbd39
