-- Prove2me | Theorems.hex_55.hex_36.Thm_P2M_Formalism_MainNotions_N_Ln34_MQ_delF_mul__122d3c2ae7b6
-- name    : P2M_Formalism_MainNotions_N_Ln34_MQ_delF_mul__122d3c2ae7b6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:54.226055+00:00
-- url     : https://prove2.me/theorems/5536f8bd-ba99-56b9-a2f5-44ea86bfa060
-- title:
--   P2 M Formalism Main Notions N Ln34 MQ del F mul  122d3c2ae7b6: P2 M Formalism Main Notions N Ln34 MQ del F mul  122d3c2ae7b6
-- statement:
--   The P2 M Formalism Main Notions N Ln34 MQ del F mul  122d3c2ae7b6 construction uses the P2 M Formalism Main Notions N Ln34 MQ del F mul  122d3c2ae7b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfB.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfB.lean#L76-L81

import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Definitions.hex_5b.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Ln34_MQ_delF_mul__122d3c2ae7b6 {g h : W.Gam} (hg : g ∈ W.DelF) (hh : h ∈ W.DelF) : g * h ∈ W.DelF := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«MQ».«delF_mul'» := P2M_Formalism_MainNotions_N_Ln34_MQ_delF_mul__122d3c2ae7b6
