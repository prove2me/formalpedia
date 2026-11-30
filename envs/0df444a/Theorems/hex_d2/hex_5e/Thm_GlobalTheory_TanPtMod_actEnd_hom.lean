-- Prove2me | Theorems.hex_d2.hex_5e.Thm_GlobalTheory_TanPtMod_actEnd_hom
-- name    : GlobalTheory.TanPtMod.actEnd_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:46:22.734717+00:00
-- url     : https://prove2.me/theorems/d25e6a97-0833-5c92-b231-edf083e9d112
-- title:
--   Tan Pt Mod: act End hom
-- statement:
--   The Tan Pt Mod construction uses the act End hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EpsZeroPtEpsScalePt.lean#L126-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EpsZeroPtEpsScalePt.lean#L126-L127

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjTangentVectorAddAtPoint
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EpsZeroPtEpsScalePt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.GrpTangentPt
noncomputable section
open GlobalTheory GlobalTheory.TanPtMod
variable {S : Scheme.{0}} {k : Type} [CommRing k] (x : Sp k ⟶ S)
variable (G : Over S) [GrpObj G] [IsCommMonObj G]
variable {x G}

theorem GlobalTheory.TanPtMod.actEnd_hom {O : Type} [Ring O] (a : OActN O G) (b : O) (v : Tan x G) :
    (actEnd a b v).hom = v.hom ≫ a.act b := by sorry

attribute [defeq] GlobalTheory.TanPtMod.actEnd_hom
