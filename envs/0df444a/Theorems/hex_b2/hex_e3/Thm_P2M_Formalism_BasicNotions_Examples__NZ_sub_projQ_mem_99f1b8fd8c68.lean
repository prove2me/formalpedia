-- Prove2me | Theorems.hex_b2.hex_e3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_sub_projQ_mem_99f1b8fd8c68
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_sub_projQ_mem_99f1b8fd8c68
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:48.668311+00:00
-- url     : https://prove2.me/theorems/b2e3dcd9-b88c-5b96-99ac-cfd97d9e6402
-- title:
--   P2 M Formalism Basic Notions Examples  NZ sub proj Q mem 99f1b8fd8c68: P2 M Formalism Basic Notions Examples  NZ sub proj Q mem 99f1b8fd8c68
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ sub proj Q mem 99f1b8fd8c68 construction uses the P2 M Formalism Basic Notions Examples  NZ sub proj Q mem 99f1b8fd8c68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowP.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowP.lean#L16-L26

import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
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
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)

theorem P2M_Formalism_BasicNotions_Examples__NZ_sub_projQ_mem_99f1b8fd8c68 (μ) {x : S.Amb μ} (hx : x ∈ S.V0 μ) : x - (S.Qsp μ).starProjection x ∈ S.Usp μ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«sub_projQ_mem» := P2M_Formalism_BasicNotions_Examples__NZ_sub_projQ_mem_99f1b8fd8c68
