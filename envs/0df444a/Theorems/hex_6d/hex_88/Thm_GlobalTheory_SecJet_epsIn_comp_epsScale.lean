-- Prove2me | Theorems.hex_6d.hex_88.Thm_GlobalTheory_SecJet_epsIn_comp_epsScale
-- name    : GlobalTheory.SecJet.epsIn_comp_epsScale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:33:02.528458+00:00
-- url     : https://prove2.me/theorems/6d88d2b5-8fdf-5f79-ac7e-0f35065f7a3e
-- title:
--   Sec Jet: eps In comp eps Scale
-- statement:
--   The Sec Jet construction uses the eps In comp eps Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean#L78-L86

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_07.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.SecJet
variable {R : Type} [CommRing R]

theorem GlobalTheory.SecJet.epsIn_comp_epsScale (a : R) {k : ℕ} (j : Fin k) :
    epsIn R j ≫ epsScale R a = scaleO a k ≫ epsIn R j := by sorry
