-- Prove2me | Theorems.hex_82.hex_e5.Thm_P2M_Formalism_BasicNotions_Examples__orbGam_spec_622234c6f9cd
-- name    : P2M_Formalism_BasicNotions_Examples__orbGam_spec_622234c6f9cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:42.156731+00:00
-- url     : https://prove2.me/theorems/82e571ab-727d-5722-8205-d0167945915b
-- title:
--   P2 M Formalism Basic Notions Examples  orb Gam spec 622234c6f9cd: P2 M Formalism Basic Notions Examples  orb Gam spec 622234c6f9cd
-- statement:
--   The P2 M Formalism Basic Notions Examples  orb Gam spec 622234c6f9cd construction uses the P2 M Formalism Basic Notions Examples  orb Gam spec 622234c6f9cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RelDet.lean#L53-L55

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

theorem P2M_Formalism_BasicNotions_Examples__orbGam_spec_622234c6f9cd {N : ℕ} (L : SDLat E N) :
    L.1 = SDLat.smulLat ((orbGam L : Matrix.unitaryGroup (Fin N) E) : Matrix (Fin N) (Fin N) E) (orbRep L).1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«orbGam_spec» := P2M_Formalism_BasicNotions_Examples__orbGam_spec_622234c6f9cd
