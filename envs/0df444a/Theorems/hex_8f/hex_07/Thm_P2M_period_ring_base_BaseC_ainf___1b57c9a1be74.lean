-- Prove2me | Theorems.hex_8f.hex_07.Thm_P2M_period_ring_base_BaseC_ainf___1b57c9a1be74
-- name    : P2M_period_ring_base_BaseC_ainf___1b57c9a1be74
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:11:40.412026+00:00
-- url     : https://prove2.me/theorems/8f07fd0a-ddd5-5237-bd05-b1d22b527189
-- title:
--   P2 M period ring base Base C ainf   1b57c9a1be74: P2 M period ring base Base C ainf   1b57c9a1be74
-- statement:
--   The P2 M period ring base Base C ainf   1b57c9a1be74 construction uses the P2 M period ring base Base C ainf   1b57c9a1be74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/CoeffLMul.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/CoeffLMul.lean#L16-L17

import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Definitions.hex_6d.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_CoeffLMul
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

theorem P2M_period_ring_base_BaseC_ainf___1b57c9a1be74 : ∀ x ∈ Ainf' l, φ l x ∈ Ainf' l := by sorry

alias «period_ring_base».«BaseC».«ainf_φ» := P2M_period_ring_base_BaseC_ainf___1b57c9a1be74
