-- Prove2me | Theorems.hex_72.hex_91.Thm_P2M_Formalism_MainNotions_N_Ln34_MQ_mem_letS__cf561a37bfec
-- name    : P2M_Formalism_MainNotions_N_Ln34_MQ_mem_letS__cf561a37bfec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:54.66288+00:00
-- url     : https://prove2.me/theorems/72917cff-a6a3-5b85-b3ba-f2d7e9117c81
-- title:
--   P2 M Formalism Main Notions N Ln34 MQ mem let S  cf561a37bfec: P2 M Formalism Main Notions N Ln34 MQ mem let S  cf561a37bfec
-- statement:
--   The P2 M Formalism Main Notions N Ln34 MQ mem let S  cf561a37bfec construction uses the P2 M Formalism Main Notions N Ln34 MQ mem let S  cf561a37bfec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfD.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ModelQPfD.lean#L36-L37

import Definitions.hex_f9.hex_8c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfC
import Definitions.hex_7e.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfD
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
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem P2M_Formalism_MainNotions_N_Ln34_MQ_mem_letS__cf561a37bfec {c : ZMod n} {x : W.DD T} : x ∈ letS W T c ↔ (letE c : LetA O n) • x = x := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«MQ».«mem_letS'» := P2M_Formalism_MainNotions_N_Ln34_MQ_mem_letS__cf561a37bfec
