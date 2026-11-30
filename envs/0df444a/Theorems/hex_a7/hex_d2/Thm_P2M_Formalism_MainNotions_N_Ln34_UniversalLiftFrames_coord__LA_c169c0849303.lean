-- Prove2me | Theorems.hex_a7.hex_d2.Thm_P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_coord__LA_c169c0849303
-- name    : P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_coord__LA_c169c0849303
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:30:37.400517+00:00
-- url     : https://prove2.me/theorems/a7d294cd-3427-5339-aced-8470a4d1281e
-- title:
--   P2 M Formalism Main Notions N Ln34 Universal Lift Frames coord  LA c169c0849303: P2 M Formalism Main Notions N Ln34 Universal Lift Frames coord  LA c169c0849303
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Universal Lift Frames coord  LA c169c0849303 construction uses the P2 M Formalism Main Notions N Ln34 Universal Lift Frames coord  LA c169c0849303 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/AevalMemOfStable.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/AevalMemOfStable.lean#L61-L70

import Definitions.hex_dc.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_AevalEndApply
import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_4a.hex_ff.Def_Lemmata_PowerMembership_PowMem
import Definitions.hex_f7.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_AevalMemOfStable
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
variable (T : LocLat G Qp LL O) (π' : LetA O n) (c : ZMod n)

theorem P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_coord__LA_c169c0849303 {r : ℕ} (bL : Basis (Fin r) O (LcQ W T π' c)) (z : LA W T π' c) (i : Fin r) :
    TensorProduct.equivFinsuppOfBasisRight bL (γLA W T π' c z) i =
      W.γE W.gamK (TensorProduct.equivFinsuppOfBasisRight bL z i) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«UniversalLiftFrames».«coord_γLA» := P2M_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_coord__LA_c169c0849303
