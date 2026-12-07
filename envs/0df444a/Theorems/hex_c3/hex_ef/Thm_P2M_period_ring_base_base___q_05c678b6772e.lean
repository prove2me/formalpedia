-- Prove2me | Theorems.hex_c3.hex_ef.Thm_P2M_period_ring_base_base___q_05c678b6772e
-- name    : P2M_period_ring_base_base___q_05c678b6772e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:01:09.685031+00:00
-- url     : https://prove2.me/theorems/c3ef824a-3785-588b-8c80-eb2650d61368
-- title:
--   P2 M period ring base base   q 05c678b6772e: P2 M period ring base base   q 05c678b6772e
-- statement:
--   The P2 M period ring base base   q 05c678b6772e construction uses the P2 M period ring base base   q 05c678b6772e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/FixedBaseSurjectivity/GaloisPeriodCyclotomic.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/FixedBaseSurjectivity/GaloisPeriodCyclotomic.lean#L61-L62

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Definitions.hex_44.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_GaloisPeriodCyclotomic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open BaseA

theorem P2M_period_ring_base_base___q_05c678b6772e (l : ℕ) [Fact l.Prime] : ∀ q, ι l (qB l q) = qQ l q := by sorry

alias «period_ring_base».«base_ι_q» := P2M_period_ring_base_base___q_05c678b6772e
