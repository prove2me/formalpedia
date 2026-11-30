-- Prove2me | Theorems.hex_7b.hex_c4.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__A___f5e644c51458
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf__A___f5e644c51458
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:34:05.97667+00:00
-- url     : https://prove2.me/theorems/7bc484c9-238f-5a41-975d-7c50f8b77790
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf  A   f5e644c51458: P2 M Formalism Main Notions N Ln34 framepf  A   f5e644c51458
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf  A   f5e644c51458 construction uses the P2 M Formalism Main Notions N Ln34 framepf  A   f5e644c51458 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L32-L34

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

theorem P2M_Formalism_MainNotions_N_Ln34_framepf__A___f5e644c51458 (g : W.Gam) {a : LetA O n} (ha : a ∈ W.AΔ) : W.γA g a ∈ W.AΔ := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_γA_Δ» := P2M_Formalism_MainNotions_N_Ln34_framepf__A___f5e644c51458
