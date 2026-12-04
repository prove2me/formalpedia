-- Prove2me | Theorems.hex_c0.hex_14.Thm_P2M_period_ring_base_BaseB__D_alg_5a9aa4f025bd
-- name    : P2M_period_ring_base_BaseB__D_alg_5a9aa4f025bd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:22:34.030899+00:00
-- url     : https://prove2.me/theorems/c0142b56-f530-5f2f-bbf0-c24f97f44c83
-- title:
--   P2 M period ring base Base B  D alg 5a9aa4f025bd: P2 M period ring base Base B  D alg 5a9aa4f025bd
-- statement:
--   The P2 M period ring base Base B  D alg 5a9aa4f025bd construction uses the P2 M period ring base Base B  D alg 5a9aa4f025bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L26-L28

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open Topology Filter
open period_ring_base.BaseB
variable {l : ℕ} [Fact l.Prime]

theorem P2M_period_ring_base_BaseB__D_alg_5a9aa4f025bd (g : GQ l) (b : BdRp l) :
    σD g (algebraMap (BdRp l) (BdR l) b) = algebraMap (BdRp l) (BdR l) (toBot g • b) := by sorry

alias «period_ring_base».«BaseB».«σD_alg» := P2M_period_ring_base_BaseB__D_alg_5a9aa4f025bd
