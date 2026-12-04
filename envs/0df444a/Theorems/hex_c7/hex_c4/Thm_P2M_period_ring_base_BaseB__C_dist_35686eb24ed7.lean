-- Prove2me | Theorems.hex_c7.hex_c4.Thm_P2M_period_ring_base_BaseB__C_dist_35686eb24ed7
-- name    : P2M_period_ring_base_BaseB__C_dist_35686eb24ed7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:22:31.182479+00:00
-- url     : https://prove2.me/theorems/c7c4acd7-df74-5325-8383-a1be782b6003
-- title:
--   P2 M period ring base Base B  C dist 35686eb24ed7: P2 M period ring base Base B  C dist 35686eb24ed7
-- statement:
--   The P2 M period ring base Base B  C dist 35686eb24ed7 construction uses the P2 M period ring base Base B  C dist 35686eb24ed7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L48-L49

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

theorem P2M_period_ring_base_BaseB__C_dist_35686eb24ed7 (g : GQ l) (x y : ℂ_[l]) : dist (σC g x) (σC g y) = dist x y := by sorry

alias «period_ring_base».«BaseB».«σC_dist» := P2M_period_ring_base_BaseB__C_dist_35686eb24ed7
