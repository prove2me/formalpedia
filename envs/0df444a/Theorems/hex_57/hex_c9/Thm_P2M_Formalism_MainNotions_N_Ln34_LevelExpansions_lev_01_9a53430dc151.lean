-- Prove2me | Theorems.hex_57.hex_c9.Thm_P2M_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_01_9a53430dc151
-- name    : P2M_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_01_9a53430dc151
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:22:26.549674+00:00
-- url     : https://prove2.me/theorems/57c9a6b3-f0da-5444-bb0b-0588d1bbd7ab
-- title:
--   P2 M Formalism Main Notions N Ln34 Level Expansions lev 01 9a53430dc151: P2 M Formalism Main Notions N Ln34 Level Expansions lev 01 9a53430dc151
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Level Expansions lev 01 9a53430dc151 construction uses the P2 M Formalism Main Notions N Ln34 Level Expansions lev 01 9a53430dc151 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExpansionLowCoeffsIntegral.lean#L74-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExpansionLowCoeffsIntegral.lean#L74-L104

import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_01_9a53430dc151 (c : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p) :
    constantCoeff (W.lev c ζ letπ) = ζ - 1 ∧ coeff 1 (W.lev c ζ letπ) = ζ ∧
      (ζ - 1) * coeff 1 (W.lev c ζ W.q) = PD.p ∧ constantCoeff (W.lev c ζ W.q) = 0 := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«LevelExpansions».«levπ01» := P2M_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_01_9a53430dc151
