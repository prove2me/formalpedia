-- Prove2me | Theorems.hex_5c.hex_c3.Thm_GlobalTheory_SeeConjReord_mem_levelSubgroup_principalDatum_iff
-- name    : GlobalTheory.SeeConjReord.mem_levelSubgroup_principalDatum_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:55:49.87635+00:00
-- url     : https://prove2.me/theorems/5cc31669-d089-540c-aa7e-9c42715b374f
-- title:
--   See Conj Reord: mem level Subgroup principal Datum iff
-- statement:
--   The See Conj Reord construction uses the mem level Subgroup principal Datum iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFrameReorderingLevelData.lean#L175-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFrameReorderingLevelData.lean#L175-L190

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameReorderingLevelData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeConjReord
open Matrix Formalism.L2.Herm
variable {D : D7}

theorem GlobalTheory.SeeConjReord.mem_levelSubgroup_principalDatum_iff {T : Type} (Lc : LevCh D T) (P : LevelP Lc.Pg D.R.r ℂ) (β : GL (Fin (Yc D 0).rank) (EAf D))
    (κ : GA D (Yc D 0)) :
    κ ∈ levS (Yc D 0) β (Lc.dat0 P) ↔
      (κ ∈ GfC (Yc D 0) ∧ finE (Yc D 0) κ ∈ UA D.sp.cm (Yc D 0).gram ∧ finE (Yc D 0) κ ∈ St β) ∧
        r0 Lc β (finE (Yc D 0) κ) ∈ P.H := by sorry
