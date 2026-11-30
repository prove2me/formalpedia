-- Prove2me | Theorems.hex_b8.hex_14.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf_DelS___881cb6662a0c
-- name    : P2M_Formalism_MainNotions_N_Ln34_gradNPf_DelS___881cb6662a0c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:46.050712+00:00
-- url     : https://prove2.me/theorems/b814e8bc-b999-59fc-8eeb-7308e1a48867
-- title:
--   P2 M Formalism Main Notions N Ln34 grad NPf Del S   881cb6662a0c: P2 M Formalism Main Notions N Ln34 grad NPf Del S   881cb6662a0c
-- statement:
--   The P2 M Formalism Main Notions N Ln34 grad NPf Del S   881cb6662a0c construction uses the P2 M Formalism Main Notions N Ln34 grad NPf Del S   881cb6662a0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfA.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfA.lean#L48-L51

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_82.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfA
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem P2M_Formalism_MainNotions_N_Ln34_gradNPf_DelS___881cb6662a0c (g : W.Gam) {x : W.DD T} (hx : x ∈ DelS W T) : W.γD T g x ∈ DelS W T := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«gradNPf_DelS_γ» := P2M_Formalism_MainNotions_N_Ln34_gradNPf_DelS___881cb6662a0c
