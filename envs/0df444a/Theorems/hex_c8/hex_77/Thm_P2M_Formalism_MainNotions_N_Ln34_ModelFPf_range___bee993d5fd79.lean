-- Prove2me | Theorems.hex_c8.hex_77.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf_range___bee993d5fd79
-- name    : P2M_Formalism_MainNotions_N_Ln34_ModelFPf_range___bee993d5fd79
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:39.926124+00:00
-- url     : https://prove2.me/theorems/c8778db6-1ce5-550c-8bce-a2c2e0c96241
-- title:
--   P2 M Formalism Main Notions N Ln34 Model FPf range   bee993d5fd79: P2 M Formalism Main Notions N Ln34 Model FPf range   bee993d5fd79
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Model FPf range   bee993d5fd79 construction uses the P2 M Formalism Main Notions N Ln34 Model FPf range   bee993d5fd79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfB.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelFPfB.lean#L111-L115

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ModelFPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)

theorem P2M_Formalism_MainNotions_N_Ln34_ModelFPf_range___bee993d5fd79 {u : LA W T π' c} (hu : u ∈ LinearMap.range (toLA W T π' c ⊤)) :
    γLA W T π' c u ∈ LinearMap.range (toLA W T π' c ⊤) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«ModelFPf».«range_γ» := P2M_Formalism_MainNotions_N_Ln34_ModelFPf_range___bee993d5fd79
