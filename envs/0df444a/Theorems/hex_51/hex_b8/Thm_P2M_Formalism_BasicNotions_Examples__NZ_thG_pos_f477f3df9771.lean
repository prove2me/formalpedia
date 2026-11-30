-- Prove2me | Theorems.hex_51.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thG_pos_f477f3df9771
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_thG_pos_f477f3df9771
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:18:32.677533+00:00
-- url     : https://prove2.me/theorems/51b83506-17f2-5132-b146-8c7c0e39db9f
-- title:
--   P2 M Formalism Basic Notions Examples  NZ th G pos f477f3df9771: P2 M Formalism Basic Notions Examples  NZ th G pos f477f3df9771
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ th G pos f477f3df9771 construction uses the P2 M Formalism Basic Notions Examples  NZ th G pos f477f3df9771 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ThetaFamilyAdmissibleThree.lean#L64-L65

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_thG_pos_f477f3df9771 {W : HSp D} (h : 0 < W.rank) (Φ F) : thG D W Φ F = Φ F := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«thG_pos» := P2M_Formalism_BasicNotions_Examples__NZ_thG_pos_f477f3df9771
