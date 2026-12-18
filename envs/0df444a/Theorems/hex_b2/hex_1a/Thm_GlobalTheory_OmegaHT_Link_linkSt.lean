-- Prove2me | Theorems.hex_b2.hex_1a.Thm_GlobalTheory_OmegaHT_Link_linkSt
-- name    : GlobalTheory.OmegaHT.Link.linkSt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:31:20.15907+00:00
-- url     : https://prove2.me/theorems/b21a4d9d-8f00-5cc7-9bf6-738369408e78
-- title:
--   Link: link St
-- statement:
--   The Link construction uses the link St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaLinkStatement.lean#L163-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaLinkStatement.lean#L163-L177

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtFieldPoint
import Definitions.hex_51.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFrameTransitionCoefficients
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualFrameCoefficients
import Definitions.hex_5b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSheafLocalModelBundleStatement
import Definitions.hex_19.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtIntegralPointStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaLinkStatement
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.Link
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.Conormal GlobalTheory.DualPull GlobalTheory.TanSec
open GlobalTheory.Twist (resM resM_resM resM_self app_resM resM_smul)

theorem GlobalTheory.OmegaHT.Link.linkSt : GlobalTheory.OmegaHT.LinkSt := by sorry
