-- Prove2me | Theorems.hex_7c.hex_60.Thm_P2M_Formalism_BasicNotions_Examples__orbRep_eq_ea067fa73b0e
-- name    : P2M_Formalism_BasicNotions_Examples__orbRep_eq_ea067fa73b0e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:42.183977+00:00
-- url     : https://prove2.me/theorems/7c60d76c-b048-5414-8e85-b74c7bc40c34
-- title:
--   P2 M Formalism Basic Notions Examples  orb Rep eq ea067fa73b0e: P2 M Formalism Basic Notions Examples  orb Rep eq ea067fa73b0e
-- statement:
--   The P2 M Formalism Basic Notions Examples  orb Rep eq ea067fa73b0e construction uses the P2 M Formalism Basic Notions Examples  orb Rep eq ea067fa73b0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L47-L49

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_93.hex_57.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDetCore
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem P2M_Formalism_BasicNotions_Examples__orbRep_eq_ea067fa73b0e {N : ℕ} {L L' : SDLat E N} (h : (orbRel N) L L') : orbRep L = orbRep L' := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«orbRep_eq» := P2M_Formalism_BasicNotions_Examples__orbRep_eq_ea067fa73b0e
