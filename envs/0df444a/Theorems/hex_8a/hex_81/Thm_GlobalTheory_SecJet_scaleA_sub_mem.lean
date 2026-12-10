-- Prove2me | Theorems.hex_8a.hex_81.Thm_GlobalTheory_SecJet_scaleA_sub_mem
-- name    : GlobalTheory.SecJet.scaleA_sub_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:36:18.596483+00:00
-- url     : https://prove2.me/theorems/8a811d18-3802-5d9e-aa27-06e53f3baa29
-- title:
--   Sec Jet: scale A sub mem
-- statement:
--   The Sec Jet construction uses the scale A sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean#L108-L113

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

theorem GlobalTheory.SecJet.scaleA_sub_mem (a : R) {k : ℕ} (e : EpsAlg R k) (P : Ideal (EpsAlg R k)) [P.IsPrime] :
    scaleA a k e - e ∈ P := by sorry
