-- Prove2me | Theorems.hex_bc.hex_32.Thm_P2M_Formalism_BasicNotions_Examples__NZ_coord_of_prB_370179db3a54
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_coord_of_prB_370179db3a54
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:33:29.558219+00:00
-- url     : https://prove2.me/theorems/bc329b3d-df46-5d10-872d-0e2edb0d55a2
-- title:
--   P2 M Formalism Basic Notions Examples  NZ coord of pr B 370179db3a54: P2 M Formalism Basic Notions Examples  NZ coord of pr B 370179db3a54
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ coord of pr B 370179db3a54 construction uses the P2 M Formalism Basic Notions Examples  NZ coord of pr B 370179db3a54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L122-L126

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_coord_of_prB_370179db3a54 (h : n ≤ a) {u : En a} (hu : prB b a h u = 0) (k : Fin n) : u (Fin.castLE h k) = 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«coord_of_prB» := P2M_Formalism_BasicNotions_Examples__NZ_coord_of_prB_370179db3a54
