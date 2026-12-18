-- Prove2me | Theorems.hex_7a.hex_48.Thm_GlobalTheory_ChainPts_SysB_FormRes_formResSt
-- name    : GlobalTheory.ChainPts.SysB.FormRes.formResSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:40:29.896176+00:00
-- url     : https://prove2.me/theorems/7a481345-195a-52f8-b25b-3127ec0a5d40
-- title:
--   Form Res: form Res St
-- statement:
--   The Form Res construction uses the form Res St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValFCrdResM.lean#L54-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValFCrdResM.lean#L54-L90

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitSectionOfLocalValues
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValFCrdResM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.Twist (resM resM_resM)
open GlobalTheory.GroupBplus (AffOp Kbar genPt)
open GlobalTheory.OmegaHT (crd ToOpen)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.FormRes
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ChainPts.SysB.FormRes.formResSt : GlobalTheory.ChainPts.SysB.FormResSt := by sorry
