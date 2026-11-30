-- Prove2me | Theorems.hex_7e.hex_04.Thm_P2M_Formalism_BasicNotions_Examples__NZ_pet_rowI_4203c36575d9
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_pet_rowI_4203c36575d9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:28:45.662694+00:00
-- url     : https://prove2.me/theorems/7e047a64-0016-5f10-adb8-2b7fa90d547b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ pet row I 4203c36575d9: P2 M Formalism Basic Notions Examples  NZ pet row I 4203c36575d9
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ pet row I 4203c36575d9 construction uses the P2 M Formalism Basic Notions Examples  NZ pet row I 4203c36575d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFullColIsom.lean#L68-L72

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_pet_rowI_4203c36575d9 (μ j) (x : D.what₂.Mult μ j) (b : HF D) : petH D (rowI D μ j x) b = inner ℂ x (rowP D μ j b) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«pet_rowI» := P2M_Formalism_BasicNotions_Examples__NZ_pet_rowI_4203c36575d9
