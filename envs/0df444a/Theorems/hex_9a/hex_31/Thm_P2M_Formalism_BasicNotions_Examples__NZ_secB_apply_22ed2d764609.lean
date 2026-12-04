-- Prove2me | Theorems.hex_9a.hex_31.Thm_P2M_Formalism_BasicNotions_Examples__NZ_secB_apply_22ed2d764609
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_secB_apply_22ed2d764609
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:32:09.847374+00:00
-- url     : https://prove2.me/theorems/9a3127e4-f2bd-5953-b855-7ca623c7edf9
-- title:
--   P2 M Formalism Basic Notions Examples  NZ sec B apply 22ed2d764609: P2 M Formalism Basic Notions Examples  NZ sec B apply 22ed2d764609
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ sec B apply 22ed2d764609 construction uses the P2 M Formalism Basic Notions Examples  NZ sec B apply 22ed2d764609 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L106-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L106-L106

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_secB_apply_22ed2d764609 (y : EE) (i : Fin a) : secB b a y i = if hi : (i : ℕ) < n then b.repr y ⟨i, hi⟩ else 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«secB_apply» := P2M_Formalism_BasicNotions_Examples__NZ_secB_apply_22ed2d764609
