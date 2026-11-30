-- Prove2me | Theorems.hex_71.hex_20.Thm_P2M_Formalism_MainNotions_N_Ln34_gradNPf_letS___93df763808f8
-- name    : P2M_Formalism_MainNotions_N_Ln34_gradNPf_letS___93df763808f8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:42.867684+00:00
-- url     : https://prove2.me/theorems/7120474b-0996-50a5-a8b7-023eac0c1efe
-- title:
--   P2 M Formalism Main Notions N Ln34 grad NPf let S   93df763808f8: P2 M Formalism Main Notions N Ln34 grad NPf let S   93df763808f8
-- statement:
--   The P2 M Formalism Main Notions N Ln34 grad NPf let S   93df763808f8 construction uses the P2 M Formalism Main Notions N Ln34 grad NPf let S   93df763808f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfA.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/GradNPfA.lean#L60-L64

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

theorem P2M_Formalism_MainNotions_N_Ln34_gradNPf_letS___93df763808f8 (g : W.Gam) (c : ZMod n) {x : W.DD T} (hx : x ∈ letS W T c) :
    W.γD T g x ∈ letS W T c := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«gradNPf_letS_γ» := P2M_Formalism_MainNotions_N_Ln34_gradNPf_letS___93df763808f8
