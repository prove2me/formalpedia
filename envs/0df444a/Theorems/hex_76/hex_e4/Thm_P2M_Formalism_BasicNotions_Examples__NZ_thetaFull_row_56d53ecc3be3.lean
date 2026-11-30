-- Prove2me | Theorems.hex_76.hex_e4.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_row_56d53ecc3be3
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_row_56d53ecc3be3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:46:25.20659+00:00
-- url     : https://prove2.me/theorems/76e4ff0d-c7f4-5b56-95bd-0a3fa11c655b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ theta Full row 56d53ecc3be3: P2 M Formalism Basic Notions Examples  NZ theta Full row 56d53ecc3be3
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ theta Full row 56d53ecc3be3 construction uses the P2 M Formalism Basic Notions Examples  NZ theta Full row 56d53ecc3be3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L177-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L177-L180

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_row_56d53ecc3be3 : (thetaFull D).TieRowIsom := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«thetaFull_row» := P2M_Formalism_BasicNotions_Examples__NZ_thetaFull_row_56d53ecc3be3
