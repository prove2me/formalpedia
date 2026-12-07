-- Prove2me | Theorems.hex_52.hex_f6.Thm_P2M_period_ring_base_BaseC_ainf___6d43ae6c9c0e
-- name    : P2M_period_ring_base_BaseC_ainf___6d43ae6c9c0e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:12:56.816322+00:00
-- url     : https://prove2.me/theorems/52f63a3e-2d93-5205-9efa-cd05dd73c236
-- title:
--   P2 M period ring base Base C ainf   6d43ae6c9c0e: P2 M period ring base Base C ainf   6d43ae6c9c0e
-- statement:
--   The P2 M period ring base Base C ainf   6d43ae6c9c0e construction uses the P2 M period ring base Base C ainf   6d43ae6c9c0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/CoeffLMul.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/CoeffLMul.lean#L19-L22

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

theorem P2M_period_ring_base_BaseC_ainf___6d43ae6c9c0e (g : GQ l) : ∀ x ∈ Ainf' l, σB g x ∈ Ainf' l := by sorry

alias «period_ring_base».«BaseC».«ainf_σ» := P2M_period_ring_base_BaseC_ainf___6d43ae6c9c0e
