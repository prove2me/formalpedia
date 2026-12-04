-- Prove2me | Theorems.hex_51.hex_58.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sum_smul_eb_c53bd0be0ea1
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_sum_smul_eb_c53bd0be0ea1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:33:40.132173+00:00
-- url     : https://prove2.me/theorems/51588cf4-38db-533d-b5fe-8372ad37a18b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ sum smul eb c53bd0be0ea1: P2 M Formalism Basic Notions Examples  NZ sum smul eb c53bd0be0ea1
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ sum smul eb c53bd0be0ea1 construction uses the P2 M Formalism Basic Notions Examples  NZ sum smul eb c53bd0be0ea1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L150-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L150-L152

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_sum_smul_eb_c53bd0be0ea1 (z : Fin a → ℂ) : ∑ i, z i • eb a i = WithLp.toLp 2 z := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«sum_smul_eb» := P2M_Formalism_BasicNotions_Examples__NZ_sum_smul_eb_c53bd0be0ea1
