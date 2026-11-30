-- Prove2me | Theorems.hex_9a.hex_fe.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_wt_nonneg_e00d2eb60a06
-- name    : P2M_Formalism_BasicNotions_Examples__PlOver_wt_nonneg_e00d2eb60a06
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:53:03.356392+00:00
-- url     : https://prove2.me/theorems/9afec95d-eb1e-4493-8545-688779caee28
-- title:
--   P2 M Formalism Basic Notions Examples  Pl Over wt nonneg e00d2eb60a06: P2 M Formalism Basic Notions Examples  Pl Over wt nonneg e00d2eb60a06
-- statement:
--   The P2 M Formalism Basic Notions Examples  Pl Over wt nonneg e00d2eb60a06 construction uses the P2 M Formalism Basic Notions Examples  Pl Over wt nonneg e00d2eb60a06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L126-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlOver.lean#L126-L127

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

theorem P2M_Formalism_BasicNotions_Examples__PlOver_wt_nonneg_e00d2eb60a06 (p : ℕ) (w : D.what₂.places.Pl) : 0 ≤ wt D p w := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«PlOver».«wt_nonneg» := P2M_Formalism_BasicNotions_Examples__PlOver_wt_nonneg_e00d2eb60a06
