-- Prove2me | Theorems.hex_64.hex_b9.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__E_0f1274c96264
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf__E_0f1274c96264
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:34:45.921344+00:00
-- url     : https://prove2.me/theorems/64b9afca-8348-59fa-987f-bf0af79345fd
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf  E 0f1274c96264: P2 M Formalism Main Notions N Ln34 framepf  E 0f1274c96264
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf  E 0f1274c96264 construction uses the P2 M Formalism Main Notions N Ln34 framepf  E 0f1274c96264 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L103-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L103-L114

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
variable {e s' : ℕ} {π' : LetA O n} {E : ZMod n → Polynomial O}
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W e s' π' E)
include hR

theorem P2M_Formalism_MainNotions_N_Ln34_framepf__E_0f1274c96264 (hs : W.s = 1) (g : W.Gam) :
    ∃ t ∈ W.AΔ, W.γA g (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') = Formalism.MainNotions.DeltaInvariantLattices.Eat E π' * t := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_γE» := P2M_Formalism_MainNotions_N_Ln34_framepf__E_0f1274c96264
