-- Prove2me | Theorems.hex_be.hex_d2.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_secB_c37c45d21e46
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_inner_secB_c37c45d21e46
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:33:28.104063+00:00
-- url     : https://prove2.me/theorems/bed26209-3969-5688-a15c-6a395d25baa1
-- title:
--   P2 M Formalism Basic Notions Examples  NZ inner sec B c37c45d21e46: P2 M Formalism Basic Notions Examples  NZ inner sec B c37c45d21e46
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ inner sec B c37c45d21e46 construction uses the P2 M Formalism Basic Notions Examples  NZ inner sec B c37c45d21e46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L140-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L140-L148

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
variable {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)

theorem P2M_Formalism_BasicNotions_Examples__NZ_inner_secB_c37c45d21e46 (h : n ≤ a) (y z : EE) : inner ℂ (secB b a y) (secB b a z) = inner ℂ y z := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«inner_secB» := P2M_Formalism_BasicNotions_Examples__NZ_inner_secB_c37c45d21e46
