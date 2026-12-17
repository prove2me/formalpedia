-- Prove2me | Theorems.hex_9a.hex_61.Thm_GlobalTheory_Desc_gaussAt_chart_of_height_one
-- name    : GlobalTheory.Desc.gaussAt_chart_of_height_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:19:24.720061+00:00
-- url     : https://prove2.me/theorems/9a61e045-3a54-5a0c-ad92-b4c346f71f9b
-- title:
--   Desc: gauss At chart of height one
-- statement:
--   The Desc construction uses the gauss At chart of height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAtHeightOneVerticalPoint.lean#L284-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAtHeightOneVerticalPoint.lean#L284-L360

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentDataChartsCommonStatement
import Definitions.hex_87.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussPropertySemiAbelianFlatBaseChangeDvrStatement
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVertOfMem
import Definitions.hex_03.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEmbeddings
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAtHeightOneVerticalPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
noncomputable section
open GlobalTheory.Desc
open GaussDvr

theorem GlobalTheory.Desc.gaussAt_chart_of_height_one : ∀ (σ : Setup) (p : Sp σ.R) (z : (σ.C p).G.left), p.asIdeal.height = 1 → Vert (σ.C p).G.hom (σ.ρ p σ.f) z → GaussAt (GlobalTheory.Desc.cst (σ.C p).G.hom) (maximalIdeal (σ.C p).R) (σ.θ p) (σ.W p) (regSet z) := by sorry
