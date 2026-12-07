-- Prove2me | Theorems.hex_4a.hex_4d.Thm_P2M_period_ring_base_BaseC___aB_f4bbae51a6fc
-- name    : P2M_period_ring_base_BaseC___aB_f4bbae51a6fc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:05:58.224661+00:00
-- url     : https://prove2.me/theorems/4a4d6c66-14c9-54b3-9069-d4763ea764e9
-- title:
--   P2 M period ring base Base C   a B f4bbae51a6fc: P2 M period ring base Base C   a B f4bbae51a6fc
-- statement:
--   The P2 M period ring base Base C   a B f4bbae51a6fc construction uses the P2 M period ring base Base C   a B f4bbae51a6fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/ABInjective.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/ABInjective.lean#L42-L45

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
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
open period_ring_base.BaseC
variable {l : ℕ} [Fact l.Prime]

theorem P2M_period_ring_base_BaseC___aB_f4bbae51a6fc (a : AInf ℂ_[l] l) : φ l (aB l a) = aB l (WittVector.frobenius a) := by sorry

alias «period_ring_base».«BaseC».«φ_aB» := P2M_period_ring_base_BaseC___aB_f4bbae51a6fc
