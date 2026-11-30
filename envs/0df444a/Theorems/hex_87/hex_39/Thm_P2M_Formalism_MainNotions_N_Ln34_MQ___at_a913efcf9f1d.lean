-- Prove2me | Theorems.hex_87.hex_39.Thm_P2M_Formalism_MainNotions_N_Ln34_MQ___at_a913efcf9f1d
-- name    : P2M_Formalism_MainNotions_N_Ln34_MQ___at_a913efcf9f1d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:05.853286+00:00
-- url     : https://prove2.me/theorems/8739d9b3-0909-5e95-8cda-e706792b3d88
-- title:
--   P2 M Formalism Main Notions N Ln34 MQ   at a913efcf9f1d: P2 M Formalism Main Notions N Ln34 MQ   at a913efcf9f1d
-- statement:
--   The P2 M Formalism Main Notions N Ln34 MQ   at a913efcf9f1d construction uses the P2 M Formalism Main Notions N Ln34 MQ   at a913efcf9f1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfC.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfC.lean#L22-L25

import Definitions.hex_5b.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfB
import Definitions.hex_f9.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfC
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

theorem P2M_Formalism_MainNotions_N_Ln34_MQ___at_a913efcf9f1d (s' : ℕ) (π' : LetA O n) (w₁ : (LetA O n)ˣ) (hπ : π' = w₁ * (letπ : LetA O n) ^ s') (i : ZMod n) :
    π' i = (w₁ : LetA O n) i * PowerSeries.X ^ s' := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«MQ».«π_at» := P2M_Formalism_MainNotions_N_Ln34_MQ___at_a913efcf9f1d
