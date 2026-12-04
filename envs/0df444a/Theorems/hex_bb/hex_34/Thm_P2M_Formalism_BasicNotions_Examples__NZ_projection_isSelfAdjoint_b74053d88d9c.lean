-- Prove2me | Theorems.hex_bb.hex_34.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projection_isSelfAdjoint_b74053d88d9c
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_projection_isSelfAdjoint_b74053d88d9c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:33:42.417036+00:00
-- url     : https://prove2.me/theorems/bb340b17-6b7a-567b-8413-7d8847b43a9b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ projection is Self Adjoint b74053d88d9c: P2 M Formalism Basic Notions Examples  NZ projection is Self Adjoint b74053d88d9c
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ projection is Self Adjoint b74053d88d9c construction uses the P2 M Formalism Basic Notions Examples  NZ projection is Self Adjoint b74053d88d9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L82-L87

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_projection_isSelfAdjoint_b74053d88d9c : (eP a n1).IsSymmetric := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«projection_isSelfAdjoint» := P2M_Formalism_BasicNotions_Examples__NZ_projection_isSelfAdjoint_b74053d88d9c
