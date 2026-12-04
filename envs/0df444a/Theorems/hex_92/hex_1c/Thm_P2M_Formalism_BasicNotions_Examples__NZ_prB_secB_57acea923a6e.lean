-- Prove2me | Theorems.hex_92.hex_1c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prB_secB_57acea923a6e
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_prB_secB_57acea923a6e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:32:09.989931+00:00
-- url     : https://prove2.me/theorems/921cefaa-0d39-576d-a80c-46e8120f4c6b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ pr B sec B 57acea923a6e: P2 M Formalism Basic Notions Examples  NZ pr B sec B 57acea923a6e
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ pr B sec B 57acea923a6e construction uses the P2 M Formalism Basic Notions Examples  NZ pr B sec B 57acea923a6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L108-L113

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_prB_secB_57acea923a6e (h : n ≤ a) (y : EE) : prB b a h (secB b a y) = y := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«prB_secB» := P2M_Formalism_BasicNotions_Examples__NZ_prB_secB_57acea923a6e
