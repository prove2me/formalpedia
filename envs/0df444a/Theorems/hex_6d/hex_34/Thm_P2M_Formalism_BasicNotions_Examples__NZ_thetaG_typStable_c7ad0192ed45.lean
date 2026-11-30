-- Prove2me | Theorems.hex_6d.hex_34.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thetaG_typStable_c7ad0192ed45
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_thetaG_typStable_c7ad0192ed45
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:55:43.327059+00:00
-- url     : https://prove2.me/theorems/6d34f08e-8714-558d-8851-e75c11295b44
-- title:
--   P2 M Formalism Basic Notions Examples  NZ theta G typ Stable c7ad0192ed45: P2 M Formalism Basic Notions Examples  NZ theta G typ Stable c7ad0192ed45
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ theta G typ Stable c7ad0192ed45 construction uses the P2 M Formalism Basic Notions Examples  NZ theta G typ Stable c7ad0192ed45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L192-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L192-L193

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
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

theorem P2M_Formalism_BasicNotions_Examples__NZ_thetaG_typStable_c7ad0192ed45 : Formalism.MainNotions.ZetaProductPairs.TypStable (thetaG D) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«thetaG_typStable» := P2M_Formalism_BasicNotions_Examples__NZ_thetaG_typStable_c7ad0192ed45
