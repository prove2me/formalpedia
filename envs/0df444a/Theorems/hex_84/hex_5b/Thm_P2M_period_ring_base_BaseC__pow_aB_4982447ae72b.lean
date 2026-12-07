-- Prove2me | Theorems.hex_84.hex_5b.Thm_P2M_period_ring_base_BaseC__pow_aB_4982447ae72b
-- name    : P2M_period_ring_base_BaseC__pow_aB_4982447ae72b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:11:40.226685+00:00
-- url     : https://prove2.me/theorems/845be8a1-af3e-5062-abc6-6170a827f4bf
-- title:
--   P2 M period ring base Base C  pow a B 4982447ae72b: P2 M period ring base Base C  pow a B 4982447ae72b
-- statement:
--   The P2 M period ring base Base C  pow a B 4982447ae72b construction uses the P2 M period ring base Base C  pow a B 4982447ae72b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/CoeffLMul.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/AinfPlusInjectivity/CoeffLMul.lean#L40-L45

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

theorem P2M_period_ring_base_BaseC__pow_aB_4982447ae72b (h : ℕ) (a : AInf ℂ_[l] l) :
    (φ l ^ h) (aB l a) = aB l ((WittVector.frobenius : AInf ℂ_[l] l →+* AInf ℂ_[l] l)^[h] a) := by sorry

alias «period_ring_base».«BaseC».«φpow_aB» := P2M_period_ring_base_BaseC__pow_aB_4982447ae72b
