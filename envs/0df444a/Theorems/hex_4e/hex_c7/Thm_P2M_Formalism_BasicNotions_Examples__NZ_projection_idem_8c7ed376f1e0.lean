-- Prove2me | Theorems.hex_4e.hex_c7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projection_idem_8c7ed376f1e0
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_projection_idem_8c7ed376f1e0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:32:12.94701+00:00
-- url     : https://prove2.me/theorems/4ec7985f-ace2-5c28-ae4c-025763136714
-- title:
--   P2 M Formalism Basic Notions Examples  NZ projection idem 8c7ed376f1e0: P2 M Formalism Basic Notions Examples  NZ projection idem 8c7ed376f1e0
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ projection idem 8c7ed376f1e0 construction uses the P2 M Formalism Basic Notions Examples  NZ projection idem 8c7ed376f1e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L77-L80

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_projection_idem_8c7ed376f1e0 : eP a n1 ∘ₗ eP a n1 = eP a n1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«projection_idem» := P2M_Formalism_BasicNotions_Examples__NZ_projection_idem_8c7ed376f1e0
