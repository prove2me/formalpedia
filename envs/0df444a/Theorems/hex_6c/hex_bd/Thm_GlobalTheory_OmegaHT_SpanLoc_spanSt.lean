-- Prove2me | Theorems.hex_6c.hex_bd.Thm_GlobalTheory_OmegaHT_SpanLoc_spanSt
-- name    : GlobalTheory.OmegaHT.SpanLoc.spanSt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:44:34.130857+00:00
-- url     : https://prove2.me/theorems/6cbdc2fd-fb73-547a-afaa-3521be791c01
-- title:
--   Span Loc: span St
-- statement:
--   The Span Loc construction uses the span St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaSpanStatement.lean#L205-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaSpanStatement.lean#L205-L229

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_ce.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaSpanStatement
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM resM_resM resM_smul resM_self)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.FieldPtGlue
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.SpanLoc

theorem GlobalTheory.OmegaHT.SpanLoc.spanSt : GlobalTheory.OmegaHT.SpanSt := by sorry
