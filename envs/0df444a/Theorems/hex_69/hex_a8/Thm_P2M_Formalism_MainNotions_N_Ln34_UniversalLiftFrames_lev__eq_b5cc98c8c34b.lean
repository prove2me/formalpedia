-- Prove2me | Theorems.hex_69.hex_a8.Thm_P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_lev__eq_b5cc98c8c34b
-- name    : P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_lev__eq_b5cc98c8c34b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:51:40.316056+00:00
-- url     : https://prove2.me/theorems/69a89863-1f0a-4849-bae3-f6ddbbdaf2ca
-- title:
--   P2 M Formalism Main Notions N Ln34 Universal Lift Frames lev  eq b5cc98c8c34b: P2 M Formalism Main Notions N Ln34 Universal Lift Frames lev  eq b5cc98c8c34b
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Universal Lift Frames lev  eq b5cc98c8c34b construction uses the P2 M Formalism Main Notions N Ln34 Universal Lift Frames lev  eq b5cc98c8c34b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LevConstOfEv.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/LevConstOfEv.lean#L52-L54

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

theorem P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_lev__eq_b5cc98c8c34b (h0 : constantCoeff (W.lev c ζ Eπ) = 0) :
    W.lev c ζ (Eπ ^ h') = X ^ h' * Vs W c ζ Eπ ^ h' := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«UniversalLiftFrames».«levΛ_eq» := P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_lev__eq_b5cc98c8c34b
