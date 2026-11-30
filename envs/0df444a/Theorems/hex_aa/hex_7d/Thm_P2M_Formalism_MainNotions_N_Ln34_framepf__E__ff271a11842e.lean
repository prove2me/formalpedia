-- Prove2me | Theorems.hex_aa.hex_7d.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__E__ff271a11842e
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf__E__ff271a11842e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:34:03.902837+00:00
-- url     : https://prove2.me/theorems/aa7d4657-286d-5055-897e-4b2dcf44445f
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf  E  ff271a11842e: P2 M Formalism Main Notions N Ln34 framepf  E  ff271a11842e
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf  E  ff271a11842e construction uses the P2 M Formalism Main Notions N Ln34 framepf  E  ff271a11842e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfEqv.lean#L116-L120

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

theorem P2M_Formalism_MainNotions_N_Ln34_framepf__E__ff271a11842e (hs : W.s = 1) (g : W.Gam) :
    ∃ t ∈ W.AΔ, Formalism.MainNotions.DeltaInvariantLattices.Eat E π' = W.γA g (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') * t := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_γE'» := P2M_Formalism_MainNotions_N_Ln34_framepf__E__ff271a11842e
