-- Prove2me | Theorems.hex_c0.hex_49.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_serMul_sum
-- name    : Formalism.MainNotions.N.Ln34.UniversalLiftFrames.serMul_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:12:29.064131+00:00
-- url     : https://prove2.me/theorems/c049804b-24fc-4dda-9348-7ea5b4a4038c
-- title:
--   Universal Lift Frames: ser Mul sum
-- statement:
--   The Universal Lift Frames construction uses the ser Mul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftFrame.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UniversalLiftFrame.lean#L61-L68

import Definitions.hex_12.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionHypothesis
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_f7.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_AevalMemOfStable
import Definitions.hex_43.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DecompCoord
import Definitions.hex_26.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftFrame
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}

theorem Formalism.MainNotions.N.Ln34.UniversalLiftFrames.serMul_sum {V : Type} [AddCommGroup V] [Module LL V] (gp : PowerSeries LL) {ι : Type*}
    (s : Finset ι) (F : ι → ℤ → V) (m₀ : ℤ) (hF : ∀ k, ∀ t < m₀, F k t = 0) (i : ℤ) :
    serMul gp (fun t => ∑ k ∈ s, F k t) i = ∑ k ∈ s, serMul gp (F k) i := by sorry
