-- Prove2me | Theorems.hex_8d.hex_07.Thm_period_ring_base_BaseC_ainf_eig
-- name    : period_ring_base.BaseC.ainf_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:13:12.290466+00:00
-- url     : https://prove2.me/theorems/8d07cdb9-3725-5492-8e28-5a5c46ceafa0
-- title:
--   Base C: ainf eig
-- statement:
--   The Base C construction uses the ainf eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/CoeffLMul.lean#L66-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/CoeffLMul.lean#L66-L111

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

theorem period_ring_base.BaseC.ainf_eig (h : ℕ) (m : ℤ) (hm : m ≠ 0) (x : B l) (hx : x ∈ Ainf' l) (he : Eig h m x) : x = 0 := by sorry
