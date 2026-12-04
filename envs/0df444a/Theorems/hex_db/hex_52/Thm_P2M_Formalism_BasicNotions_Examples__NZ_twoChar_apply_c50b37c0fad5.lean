-- Prove2me | Theorems.hex_db.hex_52.Thm_P2M_Formalism_BasicNotions_Examples__NZ_twoChar_apply_c50b37c0fad5
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_twoChar_apply_c50b37c0fad5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:33:39.628384+00:00
-- url     : https://prove2.me/theorems/db52305d-871f-5c49-9795-201d92300d32
-- title:
--   P2 M Formalism Basic Notions Examples  NZ two Char apply c50b37c0fad5: P2 M Formalism Basic Notions Examples  NZ two Char apply c50b37c0fad5
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ two Char apply c50b37c0fad5 construction uses the P2 M Formalism Basic Notions Examples  NZ two Char apply c50b37c0fad5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L23-L24

import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {Z V : Type} [CommSemiring Z] [Algebra ℂ Z] [AddCommGroup V] [Module ℂ V]

theorem P2M_Formalism_BasicNotions_Examples__NZ_twoChar_apply_c50b37c0fad5 (χ1 χ0 : Z →ₐ[ℂ] ℂ) (E : Module.End ℂ V) (hE : E * E = E) (z : Z) :
    twoChar χ1 χ0 E hE z = χ1 z • E + χ0 z • (1 - E) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«twoChar_apply» := P2M_Formalism_BasicNotions_Examples__NZ_twoChar_apply_c50b37c0fad5
