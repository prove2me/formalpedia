-- Prove2me | Theorems.hex_ae.hex_a1.Thm_P2M_Formalism_BasicNotions_Examples__TwCore_nonempty_of_ne_39e6f53930d6
-- name    : P2M_Formalism_BasicNotions_Examples__TwCore_nonempty_of_ne_39e6f53930d6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:07.501839+00:00
-- url     : https://prove2.me/theorems/aea13725-b6ce-5cc4-a0d3-3100652da3ea
-- title:
--   P2 M Formalism Basic Notions Examples  Tw Core nonempty of ne 39e6f53930d6: P2 M Formalism Basic Notions Examples  Tw Core nonempty of ne 39e6f53930d6
-- statement:
--   The P2 M Formalism Basic Notions Examples  Tw Core nonempty of ne 39e6f53930d6 construction uses the P2 M Formalism Basic Notions Examples  Tw Core nonempty of ne 39e6f53930d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RangeInclEqSpan.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RangeInclEqSpan.lean#L59-L62

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_ef.hex_83.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BasisOfBasisF
import Definitions.hex_90.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RangeInclEqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂}
attribute [instance] NzIn.ixF NzIn.ixD NzIn.ixMF NzIn.ixMD
open Formalism.BasicNotions.Examples₂.TwCore
variable (C : TwCore R H what₂ LL0 N) (I : NzIn C)

theorem P2M_Formalism_BasicNotions_Examples__TwCore_nonempty_of_ne_39e6f53930d6 {ι V : Type} [Zero V] {x : ι → V} (hx : x ≠ 0) : Nonempty ι := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«TwCore».«nonempty_of_ne» := P2M_Formalism_BasicNotions_Examples__TwCore_nonempty_of_ne_39e6f53930d6
