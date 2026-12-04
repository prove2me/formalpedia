-- Prove2me | Theorems.hex_5f.hex_f2.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eP_secB_d2cb118aae14
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eP_secB_d2cb118aae14
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:32:25.469554+00:00
-- url     : https://prove2.me/theorems/5ff2bdee-af64-5421-8236-c08a7b4595fb
-- title:
--   P2 M Formalism Basic Notions Examples  NZ e P sec B d2cb118aae14: P2 M Formalism Basic Notions Examples  NZ e P sec B d2cb118aae14
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ e P sec B d2cb118aae14 construction uses the P2 M Formalism Basic Notions Examples  NZ e P sec B d2cb118aae14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L115-L120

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_eP_secB_d2cb118aae14 (hn : n ≤ n1) (y : EE) : eP a n1 (secB b a y) = secB b a y := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eP_secB» := P2M_Formalism_BasicNotions_Examples__NZ_eP_secB_d2cb118aae14
