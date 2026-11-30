-- Prove2me | Theorems.hex_b2.hex_43.Thm_P2M_Formalism_MainNotions_N_Ln34_u2ringPfB_q__ne_zero_f6f59f0154be
-- name    : P2M_Formalism_MainNotions_N_Ln34_u2ringPfB_q__ne_zero_f6f59f0154be
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:09:02.608294+00:00
-- url     : https://prove2.me/theorems/b243240b-9fa6-4982-b18d-30811e39fdf1
-- title:
--   P2 M Formalism Main Notions N Ln34 u2ring Pf B q  ne zero f6f59f0154be: P2 M Formalism Main Notions N Ln34 u2ring Pf B q  ne zero f6f59f0154be
-- statement:
--   The P2 M Formalism Main Notions N Ln34 u2ring Pf B q  ne zero f6f59f0154be construction uses the P2 M Formalism Main Notions N Ln34 u2ring Pf B q  ne zero f6f59f0154be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfBSingleMem.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/U2ringPfBSingleMem.lean#L48-L58

import Mathlib
import Definitions.hex_f3.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingAll
import Definitions.hex_73.hex_5c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_BlockProductRing
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_e9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfBSingleMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_Ln34_u2ringPfB_q__ne_zero_f6f59f0154be [IsDomain O] [CharZero O] (hp : PD.p ≠ 0) : W.q₀ ≠ 0 := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«u2ringPfB_q₀_ne_zero» := P2M_Formalism_MainNotions_N_Ln34_u2ringPfB_q__ne_zero_f6f59f0154be
