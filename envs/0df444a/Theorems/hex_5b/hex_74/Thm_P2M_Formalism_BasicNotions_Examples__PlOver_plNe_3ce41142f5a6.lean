-- Prove2me | Theorems.hex_5b.hex_74.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_plNe_3ce41142f5a6
-- name    : P2M_Formalism_BasicNotions_Examples__PlOver_plNe_3ce41142f5a6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T14:00:47.2131+00:00
-- url     : https://prove2.me/theorems/5b74253c-dfdd-5098-8585-9213103d5adb
-- title:
--   P2 M Formalism Basic Notions Examples  Pl Over pl Ne 3ce41142f5a6: P2 M Formalism Basic Notions Examples  Pl Over pl Ne 3ce41142f5a6
-- statement:
--   The P2 M Formalism Basic Notions Examples  Pl Over pl Ne 3ce41142f5a6 construction uses the P2 M Formalism Basic Notions Examples  Pl Over pl Ne 3ce41142f5a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L97-L100

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__PlOver_plNe_3ce41142f5a6 (p : ℕ) [Fact p.Prime] : Nonempty {w : D.what₂.places.Pl // D.what₂.places.resChar w = p} := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«PlOver».«plNe» := P2M_Formalism_BasicNotions_Examples__PlOver_plNe_3ce41142f5a6
