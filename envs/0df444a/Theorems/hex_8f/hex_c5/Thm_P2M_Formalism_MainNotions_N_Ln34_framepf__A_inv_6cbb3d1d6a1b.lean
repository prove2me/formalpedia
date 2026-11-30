-- Prove2me | Theorems.hex_8f.hex_c5.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__A_inv_6cbb3d1d6a1b
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf__A_inv_6cbb3d1d6a1b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:23.651135+00:00
-- url     : https://prove2.me/theorems/8fc59578-d944-49ca-b02a-319d67a8f133
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf  A inv 6cbb3d1d6a1b: P2 M Formalism Main Notions N Ln34 framepf  A inv 6cbb3d1d6a1b
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf  A inv 6cbb3d1d6a1b construction uses the P2 M Formalism Main Notions N Ln34 framepf  A inv 6cbb3d1d6a1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L36-L39

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}

theorem P2M_Formalism_MainNotions_N_Ln34_framepf__A_inv_6cbb3d1d6a1b (g : W.Gam) (a : LetA O n) : W.γA g (W.γA g⁻¹ a) = a := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_γA_inv» := P2M_Formalism_MainNotions_N_Ln34_framepf__A_inv_6cbb3d1d6a1b
