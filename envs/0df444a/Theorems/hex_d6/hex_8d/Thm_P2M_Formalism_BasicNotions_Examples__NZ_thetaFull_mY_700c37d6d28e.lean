-- Prove2me | Theorems.hex_d6.hex_8d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_mY_700c37d6d28e
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_mY_700c37d6d28e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:53:55.78167+00:00
-- url     : https://prove2.me/theorems/d68daf8d-ef89-5ff7-a5a3-9fbb161b43fc
-- title:
--   P2 M Formalism Basic Notions Examples  NZ theta Full m Y 700c37d6d28e: P2 M Formalism Basic Notions Examples  NZ theta Full m Y 700c37d6d28e
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ theta Full m Y 700c37d6d28e construction uses the P2 M Formalism Basic Notions Examples  NZ theta Full m Y 700c37d6d28e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L175-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L175-L175

import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_mY_700c37d6d28e (μ : D.what₂.Tup) (j : ℕ) : (((thetaFull D).mY μ j : ℝ) : ℂ) = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«thetaFull_mY» := P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_mY_700c37d6d28e
